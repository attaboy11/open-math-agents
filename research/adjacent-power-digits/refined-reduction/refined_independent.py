from pathlib import Path
import hashlib, json, re, sys
source=Path(sys.argv[1]); text=source.read_text()
modulus=2_048_000
lift=50_000
rows={}
for base in (464895,1488895):
 residuals=list(map(int,re.search(rf'def survivors{base} : List ℕ := \[([0-9,]+)\]',text)[1].split(',')))
 # Since (n/5) changes by a multiple of modulus*lift/5, factor n^k first.
 # v2 and v5 determine the number of bottom decimal digits that are invariant.
 precisions=[]
 for k in range(1,16):
  q=(5**k)*((modulus*lift)//5);precision=0
  while q%10==0:
   q//=10;precision+=1
  precisions.append(precision)
 exceptions=[]
 for j in range(lift):
  n=base+modulus*j
  for k,maxdigits in enumerate(precisions,1):
   exact=n**k
   low=exact%(10**maxdigits)
   num_digits=min(len(str(exact)),maxdigits)
   ds=[(low//(10**i))%10 for i in range(num_digits)]
   if any(ds[i]==ds[i+1] for i in range(num_digits-1)):break
  else:exceptions.append(j)
 assert residuals==exceptions
 rows[str(base)]={'modulus':modulus,'lift':lift,'certified_progressions':lift-len(exceptions),'residual_indices':exceptions}
print(json.dumps({'sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'rows':rows,
                  'total_classes':3*lift,'certified_total':3*lift-sum(len(row['residual_indices']) for row in rows.values())},indent=2))
