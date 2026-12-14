#!/usr/bin/env python3
"""Review Bounds. All output counts refer to the supplied population only."""
import sys
sys.dont_write_bytecode=True
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import argparse
import json
from rb_common import Invalid
from rb_compare import compare
from rb_sampling import plan
from rb_fixed import draw,estimate

def build():
    p=argparse.ArgumentParser(description='Local review planning and paired binary-score decisions. Use one subcommand.',allow_abbrev=False)
    tools=p.add_subparsers(required=True,dest='command')
    def command(name,fn,text):
        parser=tools.add_parser(name,help=text,description=text,allow_abbrev=False)
        parser.set_defaults(func=fn)
        return parser
    a=command('plan',plan,'Compute exact fixed-prefix guarantees. Add --ids and --out together for an actual draw.')
    a.add_argument('--n',type=int,required=True,help='Fixed number of distinct records')
    a.add_argument('--budget',type=int,required=True,help='Number of records that can be fully checked')
    a.add_argument('--faults',type=int,required=True,help='Assumed minimum number of faulty records, not a measured rate')
    a.add_argument('--target',required=True,help='Desired lower bound, e.g. 0.95 or 95%%')
    a.add_argument('--priority',type=int,help='Assess this many fixed slots instead of optimizing')
    a.add_argument('--criterion',choices=['hit','conditional','independent','marginal'],default='hit')
    a.add_argument('--sensitivity',help='Assumed per-item recognition floor as a decimal or percentage')
    a.add_argument('--ids',help='Ranked list, one id column only, with header')
    a.add_argument('--out',help='New JSON receipt for an actual priority draw')
    for key,fn,text in [
          ('compare',compare,'Prove a winner or bound an unresolved score difference.'),
          ('draw',draw,'Draw a fixed uniform sample of all disagreements. Initial labels are ignored.'),
          ('estimate',estimate,'Analyze the complete, unmodified single-look draw.')]:
        q=command(key,fn,text)
        q.add_argument('--input',required=True,help='Original prediction file, UTF-8 CSV or JSON')
        q.add_argument('--out',required=key=='draw',help='New JSON file. Existing files are never overwritten.')
        if key!='estimate':
            q.add_argument('--empty-is-abstain',action='store_true',help='Empty strings mean intentional abstentions.')
            q.add_argument('--min-lead',type=int,help='Test whether left wins by at least this many items. Omit to determine winner or tie.')
        if key=='compare':
            q.add_argument('--exceptions',type=int,help='Upper bound on final differences outside the declared ranges, including confirmed violations.')
            q.add_argument('--limit',type=int,default=5,help='Maximum number of IDs to list if unresolved')
        if key=='draw':
            q.add_argument('--size',type=int,required=True)
            q.add_argument('--risk',required=True,help='Family error limit for this one pair at this fixed sample size, e.g. 0.01')
        if key=='estimate':q.add_argument('--draw',required=True,help='Original JSON draw receipt')
        if key!='draw':q.add_argument('--checks',required=key=='estimate',help='Verified paired differences in id,delta CSV or JSON')
    return p
def main():
    args=build().parse_args()
    try:
        if sys.version_info<(3,10):raise Invalid('Python 3.10 or newer is required.')
        res=args.func(args)
        print(json.dumps(res,ensure_ascii=True,allow_nan=False,indent=2))
    except Invalid as e:
        print(json.dumps({'error':str(e)}),file=sys.stderr);return 2
    except (OSError,UnicodeError,ValueError,ArithmeticError)as e:
        print(json.dumps({'error':'Unable to complete the calculation. Check file access, UTF-8, input size and values.','type':type(e).__name__}),file=sys.stderr)
        return 2
    return 0
if __name__=='__main__':raise SystemExit(main())
