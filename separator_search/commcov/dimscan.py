# ratio scan for single-path linear covariants Phi(C): S_sig L (x) S_al M -> S_rho L (x) S_be M, C in Lambda^2 L (x) End M
from fractions import Fraction
import itertools, math
def dim(lam, n):
    lam = list(lam)+[0]*(n-len(lam))
    num=den=1
    for i in range(n):
        for j in range(i+1,n):
            num*= lam[i]-lam[j]+j-i; den*= j-i
    return num//den
def parts(maxsize, rows):
    out=[]
    def rec(pref, rem, mx):
        out.append(tuple(pref))
        if len(pref)==rows: return
        for x in range(min(rem,mx),0,-1): rec(pref+[x], rem-x, x)
    rec([], maxsize, maxsize); return out
def addbox(l, n):
    l=list(l)+[0]
    for i in range(min(len(l),n)):
        if i==0 or l[i]<l[i-1]:
            m=l[:]; m[i]+=1; yield i, tuple(x for x in m if x)
def rembox(l):
    l=list(l)
    for i in range(len(l)):
        if i==len(l)-1 or l[i]>l[i+1]:
            m=l[:]; m[i]-=1; yield i, tuple(x for x in m if x)
res=[]
for sig in parts(6,4):
    for i,tau in addbox(sig,4):
        for i2,rho in addbox(tau,4):
            if i2!=i+1: continue
            col = tau[i]
            if len(rho)<=i2 or rho[i2]!=col: continue   # domino in same column
            for al in parts(5,5):
                for mode in ('-+','+-'):
                    gs = list(rembox(al)) if mode=='-+' else list(addbox(al,5))
                    for _,ga in gs:
                        bs = list(addbox(ga,5)) if mode=='-+' else list(rembox(ga))
                        for _,be in bs:
                            S=dim(sig,4)*dim(al,5); B=dim(tau,4)*dim(ga,5); T=dim(rho,4)*dim(be,5)
                            res.append((Fraction(min(S,T),B), sig,tau,rho,al,ga,be,S,B,T))
res.sort(reverse=True)
seen=set()
for r in res[:40]:
    print(float(r[0]), r[1:])
