import mpmath as mp, sys
def roots(m):
    out=[]
    for k in range(1,(m+1)//2):
        angle=2j*mp.pi*k; z=mp.exp(angle/m)
        for _ in range(200):
            res=m*mp.log(z)+mp.log(m+1-m*z)-angle
            sl=m/z-m/(m+1-m*z); nz=z-res/sl
            if abs(nz-z)<mp.mpf(10)**(-mp.mp.dps+10): z=nz;break
            z=nz
        out.append(z)
    return out
def G(m):
    f=[mp.mpc(1)]
    for k,z in enumerate(roots(m),1):
        if k%2==0: z=z.conjugate()
        mid=-(z+1/z); u=[mp.mpc(0)]*(len(f)+2)
        for j,c in enumerate(f):
            u[j]+=c;u[j+1]+=mid*c;u[j+2]+=c
        f=u
    n=abs(sum(f)); return [c/n for c in f]
if __name__=="__main__":
    m=int(sys.argv[1]); mp.mp.dps=m+40
    g=G(m)
    for j in range((m+1)//2):
        print(j, mp.nstr(m*g[j].real,8), mp.nstr(m*g[j].imag,8))
