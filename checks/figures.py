"""Reproduce the two vector illustrations embedded in main.tex, using Python 3.

The graph uses rational evaluations of Proposition 1 before logarithms and
rounding to plot coordinates. No measured or simulated data enter the curves.
"""
from fractions import Fraction as F
import math
def curves(i):
 p=F(i,1000); q=1-p
 A=p**4*q**6; B=2*p**6*q**8; C=2*p**10*q**11
 g4=1/(1-F(3,4)*q**4);g8=1/(1-F(7,8)*q**4)
 a=min(2,1/q); beta=p**5/(1-q**4)
 alpha=max(g4,4*beta/p);am=max(g8,4*(1+2/q)*beta);ap=max(a*g8,4*(2+1/q)*beta)
 L=alpha*B+am*C; U=alpha*A+ap*C
 l=g4*B+g8*C; u=g4*A+a*g8*C
 assert 0<l<=L<U and 0<u<=U
 return float(L),float(U),float(L/l),float(U/u)

def line(j):
    pts=[]
    for i in range(550,951 if j<2 else 1000,5):
        l,u,_,_=curves(i)
        q=(1000-i)/1000
        y=[(math.log10(l)+10)/7,(math.log10(u)+10)/7,l/(8*q**8),u/(4*q**6)][j]
        assert 0<y<1
        pts.append(f'({6*(i-550)/(400 if j<2 else 450):.4f},{4*y:.5f})')
    if j>=2: pts.append('(6,4)')
    return '\n'.join(' '.join(pts[i:i+5]) for i in range(0,len(pts),5))

def graph():
    return (r"""\begin{figure}[tbp]
\centering
\begin{tikzpicture}[font=\small,
    edgegain/.style={draw=ink,line width=1.1pt},
    capgain/.style={draw=orange!76!black,dash pattern=on 4.3pt off 2pt,line width=1.1pt},
    gridline/.style={draw=black!18,line width=.34pt}]
\begin{scope}
\node[anchor=west] at (-.9,4.52) {\textbf{(a)}\enspace Grains per vertex};
\foreach \k in {3,4,...,10}{
 \pgfmathsetmacro{\h}{4*(10-\k)/7}
 \draw[gridline] (0,\h)--(6,\h);
 \node[anchor=east] at (0,\h) {$10^{-\k}$};}
\foreach \x/\lab in {0/0.55,1.5/0.65,3/0.75,4.5/0.85,6/0.95}{
 \draw (\x,0)--++(0,-.08) node[below] {$\lab$};}
\draw (0,4)--(0,0)--(6,0);
\draw[edgegain] plot coordinates {
@L@};
\draw[capgain] plot coordinates {
@U@};
\node at (3,-.82) {Opening probability $p$};
\end{scope}
\begin{scope}[xshift=8.05cm]
\node[anchor=west] at (-.8,4.52) {\textbf{(b)}\enspace Ratio to the leading term};
\foreach \y/\lab in {0/0,1/0.25,2/0.50,3/0.75,4/1}{
 \draw[gridline] (0,\y)--(6,\y);
 \node[anchor=east] at (0,\y) {$\lab$};}
\foreach \x/\lab in {0/0.55,2/0.70,4/0.85,6/1}{
 \draw (\x,0)--++(0,-.08) node[below] {$\lab$};}
\draw (0,4)--(0,0)--(6,0);
\draw[edgegain] plot coordinates {
@RL@};
\draw[capgain] plot coordinates {
@RU@};
\draw[fill=white,line width=.8pt] (6,4) circle (2pt);
\node at (3,-.82) {Opening probability $p$};
\end{scope}
\draw[edgegain] (.55,-1.47)--(1.38,-1.47) node[right,black] {Edge correction $\lambda_-^*-m$};
\draw[capgain] (7,-1.47)--(7.83,-1.47) node[right,black] {Capacity correction $2m-1-\lambda_+^*$};
\end{tikzpicture}
\caption{How much do the attachments add to the lower bound and subtract
from the upper bound in dimension two? Panel (a) evaluates the two
corrections in~\eqref{sharp} on a logarithmic scale. Panel (b) divides
the edge correction by $8q^8$ and the capacity correction by $4q^6$.
The open circle marks their common limiting ratio as $p$ tends to one.
Neither plot requires an estimate of $m$.}
\label{corrections}
\end{figure}""".replace('@L@',line(0)).replace('@U@',line(1))
       .replace('@RL@',line(2)).replace('@RU@',line(3)))

def detours():
    short=[[(0,0),(0,y),(1,y),(1,0)] for y in (1,-1)]
    long=[(0,0),(-1,0),(-1,1),(-1,2),(0,2),(1,2),(2,2),(2,1),(2,0),(1,0)]
    bonds=[frozenset((a,b)) for path in short+[long] for a,b in zip(path,path[1:])]
    assert len(set(bonds))==len(bonds)==15
    assert all(abs(a[0]-b[0])+abs(a[1]-b[1])==1 for a,b in bonds)
    def path(seq):
        return '--'.join(f'({x},{y})' for x,y in seq)
    return r"""\begin{figure}[tbp]
\centering
\begin{tikzpicture}[x=1.16cm,y=.94cm,font=\small,
    direct/.style={dashed,draw=black!60,line width=.8pt},
    quick/.style={draw=ink,line width=1.25pt},
    longpath/.style={draw=orange!76!black,line width=1.25pt}]
\foreach \shift in {0,7.3}{
 \begin{scope}[xshift=\shift cm]
 \foreach \i in {-1,0,1,2}{
  \draw[black!14] (\i,-1)--(\i,2) (-1,\i)--(2,\i);}
 \draw[direct] (0,0)--(1,0);
 \draw[quick] @TOP@;
 \draw[quick] @BOTTOM@;
 \ifdim\shift pt>0pt
   \draw[longpath] @LONG@;
   \node at (.5,-1.62) {\textbf{(b)}\enspace A third path of length nine};
 \else
   \node at (.5,-1.62) {\textbf{(a)}\enspace Two paths of length three};
 \fi
 \foreach \i in {-1,0,1,2}{\foreach \j in {-1,0,1,2}{
  \fill (\i,\j) circle (1.35pt);}}
 \foreach \i/\name in {0/0,1/y}{
  \node[draw,circle,fill=white,inner sep=1pt,minimum size=5.1mm] at (\i,0) {$\name$};}
 \node[left] at (0,1) {$z$};
 \end{scope}}
\end{tikzpicture}
\caption{Detours around the dashed bond $0y$ in the plane.
The three paths in (b) share their endpoints but no bond. Thus the
probability that each path has a closed bond is $(1-p^3)^2(1-p^9)$.
In higher dimensions each additional coordinate direction supplies
two more three-step paths.}
\label{detours}
\end{figure}""".replace('@TOP@',path(short[0])).replace('@BOTTOM@',path(short[1])).replace('@LONG@',path(long))

if __name__ == '__main__':
    print(graph())
    print(detours())
