"""Run local checks in the public distribution. No model calls or downloads."""
from pathlib import Path
import json,sys,subprocess,argparse,os,tempfile,shutil
ROOT=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError('Use Python without -O')
cli=argparse.ArgumentParser(description=__doc__)
cli.add_argument('--paper',choices=['01','02','03','04','05','06','plugin'])
cli.add_argument('--java',action='store_true',help='Include the full Java enumeration for paper 01')
cli.add_argument('--lp',action='store_true',help='Include optional SciPy comparison for paper 04')
cli.add_argument('--verbose',action='store_true')
arg=cli.parse_args()
def run(folder,args):
    env={**os.environ,'PYTHONUTF8':'1','PYTHONDONTWRITEBYTECODE':'1','OMP_NUM_THREADS':'1'}
    env.pop('REVIEW_TEST_ROOT',None)
    p=subprocess.run(args,cwd=folder,env=env,capture_output=True,timeout=900,encoding='utf8',errors='replace')
    if p.returncode or arg.verbose:print(p.stdout,p.stderr)
    p.check_returncode()
    print('OK',folder.name,' '.join(str(i)for i in args if str(i).endswith(('.py','.java')) or str(i)in ['CheckBatches','--lp']),flush=True)
    return p.stdout
scripts={'01-boolean-queries':['check_fixed.py','check_batches.py','check_matching.py'],
    '02-ranking':['test_paired.py','test_conditional.py','reproduce.py','stress.py','unchecked.py'],
    '03-evaluation-targets':['check.py'],
    '04-detection':['check_design.py','check_tree.py','check_bibliography.py'],
    '05-coverage':['schedules.py','shorter.py','equal_step.py'],
    '06-handoffs':['check.py'],
    'plugin':['test_local.py','check_public.py']}
for key,checks in scripts.items():
    if arg.paper and not key.startswith(arg.paper):continue
    cwd=ROOT/key
    for name in checks:
        run(cwd,[sys.executable,'-B','-X','utf8',name])
    if arg.java and key.startswith('01'):
        compiler=shutil.which('javac')
        if not compiler:raise SystemExit('Install a JDK or omit --java')
        with tempfile.TemporaryDirectory(prefix='membership-')as out:
            runner=Path(compiler).resolve().with_name('java.exe' if os.name=='nt' else 'java')
            run(cwd,[compiler,'-encoding','UTF-8','-d',out,'CheckBatches.java'])
            text=run(cwd,[str(runner) if runner.exists()else 'java','-Xmx160m','-cp',out,'CheckBatches','6'])
            assert 'histories=32161442 worst=37' in text
    if arg.lp and key.startswith('04'):
        run(cwd,[sys.executable,'-B','-X','utf8','check_design.py','--lp'])
print('Selected offline checks completed.')
