s=open('/tmp/b.out').read()
import re
for m in re.finditer(r'^(error|warning): .*$',s,re.M):
    j=m.start()
    k=s.find('⊢',j)
    print(s[j:j+200])
    if k>0 and k<j+8000: print('...',s[k-300:k+1200])
    print('----')
for l in s.split('\n'):
    if 'killed' in l or 'code 137' in l: print(l)
