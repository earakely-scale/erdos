import mpmath as mp, sys, time
from rows import G
lo,hi=int(sys.argv[1]),int(sys.argv[2])
for m in range(lo,hi+1,2):
    mp.mp.dps=m+40
    g=G(m); h=(m+1)//2
    re=[m*g[j].real for j in range(h)]; im=[m*g[j].imag for j in range(h)]
    minre=min(re); minim=min(im[1:])
    monre=all(re[j+1]>re[j] for j in range(h-1)); monim=all(im[j+1]>im[j] for j in range(h-1))
    # second differences / convexity of im
    print(m, mp.nstr(minre,6), mp.nstr(minim,6), monre, monim, flush=True)
