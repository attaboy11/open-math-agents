"""Pack preorder cell bytes (255=leaf) as Lean's low-bit-first collect tree."""
import argparse
from pathlib import Path
import json

def pack(data,cap):
    pos=0
    chunks=0
    stack=[]
    def read():
        nonlocal pos
        i=pos
        x=data[pos]
        pos+=1
        if x==255:return (1,0,i,pos,None)
        l=read()
        r=read()
        return (l[0]+r[0],1+max(l[1],r[1]),i,pos,(x,l,r))
    def cook(n):
        nonlocal chunks
        leaves,h,start,end,ch=n
        if leaves<=cap:
            chunks+=1
            bits=0
            code=0
            for byte in memoryview(data)[start:end]:
                if byte!=255:
                    code|=(2*byte+1)<<bits
                    bits+=9
                else:bits+=1
            return {"k":[(leaves-1).bit_length(),h,hex(code)]}
        x,l,r=ch
        return {"br":[x,cook(l),cook(r)]}
    n=read()
    if pos!=len(data):raise ValueError("trailing bytes")
    return cook(n),{'nodes':pos,'leaves':n[0],'height':n[1],'chunks':chunks}
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('branch',type=int,choices=range(1,5))
    p.add_argument('infile',type=Path)
    p.add_argument('outfile',type=Path)
    p.add_argument('--cap',type=int,default=512)
    p.add_argument('--extra',type=int,nargs='*',default=[])
    a=p.parse_args()
    red=list({1:[106,132],2:[106],3:[102],4:[]}[a.branch])
    blue=list({1:[],2:[132],3:[106],4:[106,102]}[a.branch])
    for e in a.extra:(red if e>0 else blue).append(abs(e)-1)
    tree,stats=pack(a.infile.read_bytes(),a.cap)
    d={'p':121,'extra_red':red,'extra_blue':blue,'tree':tree}
    a.outfile.write_text(json.dumps(d,separators=(',',':'))+'\n')
    print(stats)
