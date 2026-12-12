def go(w,types,k):
 global n
 n+=1
 if len(w)==4*k+3:
  print('completion',w,flush=True)
  return
 for b in '01' if w else '0':
  r=w+b;t=set(types)
  for j in range(1,len(r)//2+1):
   x=r[-2*j:-j].count('1')
   if x==r[-j:].count('1'):t.add((j,x))
  if len(t)<=k:go(r,t,k)
for k in range(9):
 n=0;go('',set(),k)
 print(k,n)
