"""Check the actual proof sources. Direct mode expects a prepared Mathlib path. Lake mode uses your Lake environment."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
WANT={'ExactTriple.lean':('Recall.Sharp.tradeoff_schedule','Recall.Sharp.law',
                         'Recall.Sharp.mixture','Recall.Sharp.half'),
      'UniformTriple.lean':('Recall.finite_bound','Recall.randomized_bound','Recall.half_bound')}
BANNED=r'\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|extern|implemented_by|run_tac|elab|macro|syntax|initialize)\b'
AXIOMS='[propext, Classical.choice, Quot.sound]'
def require(test,what):
    if not test:raise RuntimeError(what)
def source(root):
    ans={}
    for file,expected in WANT.items():
        data=(root/file).read_bytes()
        lines=data.decode('utf8').splitlines()
        require(not re.search(BANNED,data.decode('utf8')),file+' contains disallowed tokens')
        deps=[x.split()[1] for x in lines if x.startswith('import ')]
        require(deps and all(d.startswith('Mathlib.') for d in deps),file+' imports')
        require(len([x for x in lines if x.startswith('#print axioms ')])==len(expected),file+' axiom print count')
        ans[file]={'sha256':hashlib.sha256(data).hexdigest(),'lines':len(lines),'imports':deps}
    return ans
def run(cmd,wd):
    out=subprocess.run(cmd,cwd=wd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                       env=os.environ,encoding='utf-8',errors='replace')
    require(out.returncode==0,out.stdout)
    return out.stdout.strip()
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--root',type=Path,default=ROOT,help='ASCII-path mirror with identical files if necessary')
    ap.add_argument('--lean',default='lean')
    ap.add_argument('--lake',action='store_true',help='execute lean under lake env')
    ap.add_argument('--receipt',type=Path,help='write a NEW proof-check receipt')
    ap.add_argument('--sources-only',action='store_true')
    args=ap.parse_args()
    src=source(ROOT)
    root=args.root.resolve()
    require(source(root)==src,'the two pairs of files differ')
    if args.sources_only:
        print(json.dumps(src,indent=2))
        return
    prefix=(['lake','env'] if args.lake else [])+[args.lean]
    version=run(prefix+['--version'],root)
    require('version 4.23.0,' in version,'use Lean 4.23.0')
    evidence={'version':version,'files':src,'flags':['-j2','-DwarningAsError=true']}
    for file,expected in WANT.items():
        result=run(prefix+evidence['flags']+[file],root)
        tests={k:re.search(re.escape("'"+k+"' depends on axioms: "+AXIOMS),result) is not None for k in expected}
        require(all(tests.values()),result)
        require('sorryAx' not in result,result)
        src[file]['passed']=tests
        src[file]['stdout']=result
        print(file,src[file]['sha256'],len(tests),'checks')
    if args.receipt:
        with args.receipt.open('x',encoding='utf-8',newline='\n') as f:
            json.dump(evidence,f,ensure_ascii=False,indent=2)
            f.write('\n')
if __name__=='__main__': main()
