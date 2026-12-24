# The first twenty thousand labels of a hexagonal spiral

## Original statement

Use coordinates $(x,y)$ for hexagons, with the positive axes pointing east and northeast. The six neighbor steps in counterclockwise order are
$$(0,1),\ (-1,1),\ (-1,0),\ (0,-1),\ (1,-1),\ (1,0).$$
Start at $(0,0)$ with $a(1)=2$. For each $r=1,2,\ldots$, first visit $(r,1-r)$. From there take $r-1$ steps in the first direction above and $r$ steps in each of the remaining five directions in order. This lists the $6r$ cells of ring $r$.

At each new cell write the least unused positive integer having greatest common divisor greater than $1$ with **each** already filled neighbor. The common factors may differ. Let $a(n)$ be the label at the $n$th visit, counting the center.

For $1\le n\le 20000$, verify that $a(n)$ equals row $n$ of Scott R. Shannon’s table for A396357. All twenty thousand labels are included in the target. The first sixty eight, read across rows, are

$(2,4,6,8,10,12,14,16,18,20)$  
$(15,24,22,26,28,30,3,21,36,32)$  
$(34,38,40,5,25,45,33,11,44,42)$  
$(7,35,60,9,27,39,48,46,50,52)$  
$(54,56,70,55,65,75,51,66,77,88)$  
$(58,84,49,63,90,57,69,72,78,81)$  
$(96,62,64,68,74,76,80,82)$

The earlier neighbors of the eleventh cell are exactly cells $3$ and $10$, with labels $6$ and $20$. The least possible label is $a(11)=15$.

## Source or original work

Scott R. Shannon supplied the table, diagrams and example. The coordinate rule follows Alienchisel’s axial description in Open Math Agents with the six neighbor differences listed explicitly.

## Definitions and assumptions

The center is row $1$ of the table. For example, $15$ shares the factor $3$ with $6$ and the factor $5$ with $20$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Does the hexagonal spiral starting at two reach every integer above one?

https://raw.githubusercontent.com/oeis/oeisdata/9b59c758280f870fb681f548fc4827e5ee2fc91c/seq/A396/A396357.seq

Paper 6b2bbb9748baa47a9b8b4840 / 3 / root

SHA-256: e2ed300bfcdc217d4fd6fd64812c895963170cca0b0f7feba345654c8df85089

Scott R. Shannon, OEIS A396357, revision thirty, lines two through five, eight and eleven through thirty one, the table, spiral diagram and eleventh label. The offset is on line thirty four.

%S A396357 2,4,6,8,10,12,14,16,18,20,15,24,22,26,28,30,3,21,36,32,34,38,40,5,25,
%T A396357 45,33,11,44,42,7,35,60,9,27,39,48,46,50,52,54,56,70,55,65,75,51,66,
%U A396357 77,88,58,84,49,63,90,57,69,72,78,81,96,62,64,68,74,76,80,82
%N A396357 a(1) = 2; for n > 1, a(n) is the smallest unused number placed on a hexagon spiral that has a common factor with any earlier term that is adjacent to it on the spiral.
%C A396357 A variation of A396013 and A397219 on a hexagonal spiral.
%C A396357 It is conjectured that every number greater than 1 appears.
%H A396357 Scott R. Shannon, <a href="/A396357/b396357.txt">Table of n, a(n) for n = 1..20000</a>
%H A396357 Scott R. Shannon, <a href="/A396357/a396357.png">Image of the first 1000 terms on the hexagonal spiral</a>. The number colors are graduated across the spectrum, from red to violet, to show their relative size. Small grey lines show the direction of the spiral.
%H A396357 Scott R. Shannon, <a href="/A396357/a396357_1.png">Image of the first 50000 terms on the hexagonal spiral showing their relative size</a>. Even terms are also surrounded with a white border.
%e A396357 The spiral begins:
%e A396357 .
%e A396357             77--66--51--75--65
%e A396357            /                  \
%e A396357          88   11--33--45--25   55
%e A396357         /    /              \    \
%e A396357       58   44   22--24--15   5    70
%e A396357      /    /    /          \    \    \
%e A396357    84   42   26   8---6    20   40   56
%e A396357   /    /    /    /      \    \    \    \
%e A396357  49   7   28    10   2---4   18   38   54
%e A396357   \    \    \    \          /    /    /
%e A396357    63   35   30   12--14--16   34   52
%e A396357      \    \    \              /    /
%e A396357       90   60   3---21--36--32   50   .
%e A396357         \    \                  /    .
%e A396357          57   9---27--39--48--46    .
%e A396357            \                       /
%e A396357             69--72--78--81--96--62
%e A396357 .
%e A396357 a(11) = 15 as when a(11) is placed its existing adjacent terms are 6 and 20, and 15 is the smallest unused number that has a common factor with both 6 and 20.
