"""Validation and deterministic summaries shared by local tools."""
from __future__ import annotations
import csv
import hashlib
import io
import json
import re
from fractions import Fraction as F
from pathlib import Path

class Invalid(ValueError):
    """An invalid input. Messages must not include data supplied by the user."""
def require(ok,message):
    if not ok:raise Invalid(message)
def probability(text):
    s=str(text)
    require(len(s)<=35 and re.fullmatch(r'(?:\d+(?:\.\d+)?|\.\d+)%?',s),
            'Use a decimal from 0 to 1 or a percentage with a % sign.')
    value=F(s[:-1])/100 if s.endswith('%') else F(s)
    require(0<=value<=1,'Probability outside [0,1]. Write 95% or 0.95.')
    return value
def ratio(x):
    v=F(x)
    obj={'percent':float(v*100)}
    if max(v.numerator.bit_length(),v.denominator.bit_length())<=400:
        obj['exact']=str(v)
    # Keep near-certainty from displaying as a mathematically exact endpoint.
    if v!=1 and obj['percent']==100:obj['rounded_below_one']=True
    if v!=0 and obj['percent']==0:obj['rounded_above_zero']=True
    return obj
def unique(pairs):
    d=dict(pairs)
    require(len(d)==len(pairs),'Duplicate JSON key.')
    return d
def strict_json(s):
    try:return json.loads(s,object_pairs_hook=unique,parse_constant=lambda _:fail('Nonfinite number.'))
    except Invalid:raise
    except (ValueError,TypeError,RecursionError) as ex:raise Invalid('Malformed JSON.') from ex
def fail(s):raise Invalid(s)
def text_file(filename):
    p=Path(filename)
    require(p.suffix.lower() in ('.json','.csv'),'Choose a local .csv or .json file.')
    require(not p.is_symlink() and p.is_file(),'Use a regular local file.')
    limit=32*1024*1024
    require(p.stat().st_size<=limit,'Input exceeds 32 MiB for this local reader.')
    with p.open('rb')as src:data=src.read(limit+1)
    require(len(data)<=limit,'Input exceeds 32 MiB for this local reader.')
    try:s=data.decode('utf-8-sig',errors='strict')
    except UnicodeDecodeError as e:raise Invalid('Expected UTF-8 input.') from e
    return p.suffix.lower(),s,hashlib.sha256(data).hexdigest()
def rows(filename,required,optional=()):
    ext,s,digest=text_file(filename)
    if ext=='.json':
        data=strict_json(s)
    else:
        csv.field_size_limit(262144)
        reader=csv.reader(io.StringIO(s,newline=''),strict=True)
        try:
            head=next(reader)
            require(len(set(head))==len(head),'Duplicate CSV header.')
            data=[]
            for i,v in enumerate(reader,2):
                if not v:continue
                require(len(v)==len(head),'Wrong CSV field count on row '+str(i)+'.')
                data.append(dict(zip(head,v)))
        except (StopIteration,csv.Error)as e:raise Invalid('Malformed or empty CSV.')from e
    require(isinstance(data,list) and 0<len(data)<=200000,'Expected a nonempty array or table with at most 200000 rows.')
    seen=set()
    for i,row in enumerate(data,1):
        require(isinstance(row,dict) and set(required)<=row.keys()<=set(required)|set(optional),
                'Unexpected or missing fields in record '+str(i)+'. Check the input schema.')
        code=row['id']
        require(isinstance(code,str) and 1<=len(code)<=128 and code==code.strip() and code.isprintable()
                and not any(0xD800<=ord(x)<=0xDFFF for x in code),'Invalid ID in record '+str(i)+'.')
        require(code not in seen,'Duplicate ID in record '+str(i)+'.')
        seen.add(code)
    return data,digest
def fingerprint(obj):
    return hashlib.sha256(json.dumps(obj,ensure_ascii=True,sort_keys=True,separators=(',',':'),allow_nan=False).encode()).hexdigest()
def write_new(filename,obj):
    p=Path(filename)
    require(p.suffix.lower()=='.json','Output must be a new JSON file.')
    require(not p.exists() and not p.is_symlink(),'Output already exists. Choose a new filename.')
    payload=(json.dumps(obj,ensure_ascii=False,indent=2,allow_nan=False)+'\n').encode('utf8')
    # Exclusive create, including on Windows. No overwrite or parent-directory creation.
    with p.open('xb') as f:f.write(payload)
