// JDK 17+. Exhaust all n <= 6 functions, first-batch error sites and later branches.
// The truth tables are generated directly using coordinate omissions, not graph extensions.
import java.util.Arrays;
public final class CheckBatches {
  int n, N;
  long mask;
  int[] even, odd, adj, reps;
  long[] far, options;
  long[] unique, firstError, lastError;
  long noErrorCases, lateCases, earlyCases, countTargets;
  static final long[] SWAP={0x5555555555555555L,0x3333333333333333L,0x0f0f0f0f0f0f0f0fL,0x00ff00ff00ff00ffL,0x0000ffff0000ffffL};
  private static long flip(long bits,int d){
    while(d!=0){
      int i=Integer.numberOfTrailingZeros(d);
      int k=1<<i;
      long b=SWAP[i];
      bits=((bits&b)<<k)|((bits>>>k)&b);
      d^=k;
    }
    return bits;
  }
  static void need(boolean ok){if(!ok)throw new AssertionError("bad reconstruction");}
  CheckBatches(int size){
    n=size; N=1<<(n-1);mask=(1L<<N)-1;
    even=new int[N];odd=new int[N];far=new long[N];
    for(int i=0;i<N;++i){even[i]=2*i+(Integer.bitCount(i)&1);odd[i]=even[i]^1;}
    for(int i=0;i<N;++i)for(int j=0;j<N;++j)
      if(Integer.bitCount(even[i]^odd[j])>=3)far[i]|=1L<<j;
    adj=new int[n];reps=new int[n];options=new long[n];
    unique=new long[N+n+2];firstError=unique.clone();lastError=unique.clone();
  }
  private long[] truth(){
    int size=(1<<(1<<(n-2)));
    long[] out=new long[size*n*(n-1)/2];
    int ptr=0;
    for(int a=0;a<n;++a)for(int b=a+1;b<n;++b){
      long[] block=new long[1<<(n-2)];
      for(int j=0;j<2*N;++j){
        int x=j<N?even[j]:odd[j-N];
        int u=0;
        for(int k=0;k<n;++k)if(k!=a&&k!=b)u=2*u+((x>>k)&1);
        block[u]|=1L<<j;
      }
      long v=0;out[ptr++]=0;
      for(int g=1;g<size;++g){
        v^=block[Integer.numberOfTrailingZeros(g)];out[ptr++]=v;
      }
    }
    Arrays.sort(out);return out;
  }
  // Return a bit mask on odd inputs separating the candidate extensions.
  long select(int m,long valid){
    long chosen=0;
    for(int i=0;i<m;++i)for(int j=0;j<i;++j){
      long diff=options[i]^options[j];
      if((diff&chosen)==0){
        need((diff&valid)!=0);
        chosen|=Long.lowestOneBit(diff&valid);
      }
    }
    need(Long.bitCount(chosen)<=m-1);
    return chosen;
  }
  int matching(int m,long ask,long input){
    int h=-1;
    for(int i=0;i<m;++i)if(((input^options[i])&ask)==0){need(h<0);h=i;}
    need(h>=0);return h;
  }
  void play(long w,long eAns,long oAns){
    boolean corrupt=(Long.bitCount(w)&1)!=0;
    long common=mask;int edges=0;
    for(int i=0;i<n;i++)adj[i]=(1<<i);
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
      int d=((1<<i)^(1<<j))>>>1;
      long gap=w^flip(w,d);
      if(corrupt?Long.bitCount(gap)==2:gap==0){
        adj[i]|=1<<j;adj[j]|=1<<i;edges++;
        if(corrupt)common&=gap;
      }
    }
    need(edges>=1 && common!=0);
    int t=corrupt?Long.numberOfTrailingZeros(common):0;
    long R=corrupt?w^(1L<<t):w;
    int used=0,m=0,tests=0;
    for(int i=0;i<n;i++)if((used&(1<<i))==0){
       int C=adj[i];used|=C;
       for(int j=0;j<n;j++)if((C&(1<<j))!=0)need(adj[j]==C);
       if(Integer.bitCount(C)>1){
          reps[m]=C; options[m++]=flip(R,(1<<i)>>>1);
          tests+=Integer.bitCount(C)-1;
       }
    }
    need(m>=1&&2*m<=n);
    long ask=select(m,corrupt?far[t]:mask);
    int len=Long.bitCount(ask);
    int winner=matching(m,ask,oAns);
    if(!corrupt){
      need(R==eAns && options[winner]==oAns);
      int base=N+2*len;
      need(base+(len>0?1:0)<=N+n-1);
      unique[base]++;noErrorCases++;
      // Two identical second-batch lists. Simulate a single error at either occurrence.
      for(long left=ask;left!=0;left&=left-1){
        long bit=Long.lowestOneBit(left);
        for(int copy=0;copy<2;copy++){
          long v=oAns^(copy==0?bit:0),u=oAns^(copy==1?bit:0);
          long mismatch=(u^v)&ask;
          need(mismatch==bit);
          long corrected=(v&(ask^mismatch))|(oAns&mismatch);
          need(options[matching(m,ask,corrected)]==oAns);
          lastError[base+1]++;lateCases++;
        }
      }
      return;
    }
    // Second-batch queries at all but one coordinate in EACH component, fixed in advance.
    int Q=N+len+tests;
    need(Q<=N+n-1);
    int C=reps[winner];int skip=Integer.highestOneBit(C);int flags=0;
    for(int k=C^skip;k!=0;k&=k-1){
      int unit=Integer.lowestOneBit(k);int q=t^(unit>>>1);
      need((ask&(1L<<q))==0);
      if((((oAns^options[winner])>>>q)&1)!=0)flags|=unit;
    }
    if(Integer.bitCount(flags)==1)flags|=skip;
    long predO=options[winner],predE=R;
    if(flags!=0){
      need(Integer.bitCount(flags)==2);
      int a=Integer.lowestOneBit(flags),b=a^flags;
      predE^=(1L<<t)|(1L<<(t^(flags>>>1)));
      predO^=(1L<<(t^(a>>>1)))|(1L<<(t^(b>>>1)));
    }
    need(predO==oAns&&predE==eAns);
    firstError[Q]++;earlyCases++;
  }
  void run(){
    long[] all=truth();long prev=0;
    for(long v:all){
      if(countTargets>0&&v==prev)continue;
      ++countTargets;prev=v;
      long e=v&mask,o=v>>>N;
      play(e,e,o);
      for(int i=0;i<N;++i)play(e^(1L<<i),e,o);
    }
    need(earlyCases==countTargets*N);
    need(countTargets==new int[]{0,0,2,8,70,2292,973434}[n]);
    need(firstError[N+n-1]+lastError[N+n-1]>0);
    System.out.printf("n=%d functions=%d no_error=%d first_flip=%d later_flip=%d histories=%d worst=%d\n",n,countTargets,noErrorCases,earlyCases,lateCases,noErrorCases+earlyCases+lateCases,N+n-1);
    for(int j=N;j<=N+n-1;j++)System.out.printf("  %d %d %d %d\n",j,unique[j],firstError[j],lastError[j]);
  }
  public static void main(String[] args){
    int max=Integer.parseInt(args.length>0?args[0]:"6");
    if(max<2||max>6)throw new IllegalArgumentException("use 2 to 6");
    for(int i=2;i<=max;i++)new CheckBatches(i).run();
  }
}
