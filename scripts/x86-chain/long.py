import sys
for f in sys.argv[1:]:
    for i,l in enumerate(open(f),1):
        if len(l.rstrip('\n'))>100: print(f,i,len(l))
