(* ::Package:: *)

(* ::Title:: *)
(*McCoy's Code *)


(* ::Section:: *)
(*This is a reproduction of the code that gives the results present in the article of R.Nepomechie and F. Ravanini (https://arxiv.org/abs/hep-th/0307095) . *)


(* ::Input:: *)
(**)
(**)


(* ::Subsection:: *)
(*Construction of the Rmatrix *)


(* ::Text:: *)
(*Here I use the "notations" and ways of computing present in the first chapter of the lecture notes of Frank Gohmann https://scipost.org/SciPostPhysLectNotes.16 for practicality and swiftness while dealing with tensor products and matrix products of tensors. *)


(* ::Input:: *)
(**)
(**)


(* ::Input:: *)
(*e[1,1]=({*)
(* {1, 0},*)
(* {0, 0}*)
(*});*)
(*e[1,2]=({*)
(* {0, 0},*)
(* {1, 0}*)
(*}); (*The endomorphisms Subscript[e, \[Beta]]^\[Alpha] in the paper*)*)
(*e[2 ,1]=({*)
(* {0, 1},*)
(* {0, 0}*)
(*});*)
(*e[2,2]=({*)
(* {0, 0},*)
(* {0, 1}*)
(*});*)


(* ::Input:: *)
(*RMcCoy[x_,q_]:={{{{(x q- x^-1 q^-1)/2,0},{0,(x-x^-1)/2}},{{0,0},{(q-q^-1)/2,0}}},{{{0,(q-q^-1)/2},{0,0}},{{(x-x^-1)/2,0},{0,(x q- x^-1 q^-1)/2}}}};(*Rmatrix as a tensor. Here we use the exponential form for the hyperbolic functions as advised in 2.2 of the ravanini paper*)*)


(* ::Input:: *)
(*RMcCoy[x,q] //MatrixForm*)


(* ::Input:: *)
(*ej[i1_,i2_,j_,L_]:=ArrayFlatten[ArrayFlatten[IdentityMatrix[2^j]\[TensorProduct]e[i1,i2]]\[TensorProduct]IdentityMatrix[2^(L-j)]] (*endomorphisms applied to a jth entry site of an L site tensor product*)*)


(* ::Input:: *)
(*RindMc[x_,q_,j1_,j2_,L_]:=Sum[RMcCoy[x,q][[i1,l1]][[i2,l2]] (ej[l1,i1,j1,L] . ej[l2,i2,j2,L] ),{i1,1,2},{l1,1,2},{i2,1,2},{l2,1,2}] ; (*the Subscript[R, jk] construction basically. the name of the variable is R indicies McCoy :) *)*)


(* ::Text:: *)
(*As shown in the paper the transfer matrix t(u)= Subscript[tr, 0](SuperPlus[Subscript[K, 0]](u) Subscript[T, 0](u) SuperMinus[Subscript[K, 0]](u) Subscript[T, 0]hat(u))  so we go about constructing that in the following manner *)
(**)


(* ::Input:: *)
(*tableMonodromyMc[L_,x_,q_]:=Table[RindMc[x,q,0,L-i,L],{i,0,L-1}]; (*Constructing all the Subscript[R, 0j]'s necessary for the creation of the bulk monodromy matrix*)*)
(*TbulkMc[L_,x_,q_]:=Dot@@Map[ArrayFlatten,tableMonodromyMc[L,x,q]]; (*Product Subscript[R, 0L]Subscript[R, 0L-1]...Subscript[R, 01]*)*)
(*tablehatMonodromyMc[L_,x_,q_]:=Table[RindMc[x,q,0,i,L],{i,1,L}]; *)
(*ThatMc[L_,x_,q_]:=Dot@@Map[ArrayFlatten,tablehatMonodromyMc[L,x,q]]; (*Product Subscript[R, 01]...Subscript[R, 0L] which is That*)*)


(* ::Input:: *)
(*ThatMc[3,x,q]-RindMc[x,q,0,1,3] . RindMc[x,q,0,2,3] . RindMc[x,q,0,3,3] (*some verifications*)*)


(* ::Subsubsection:: *)
(*K matrices construction*)


(* ::Input:: *)
(*K11minusMc[\[Alpha]_,\[Beta]_,x_]:=Sinh[\[Alpha]]  Cosh[\[Beta]] (x+x^-1)+ Cosh[\[Alpha]]  Sinh[\[Beta]]  (x-x^-1) ; *)
(*K22minusMc[\[Alpha]_,\[Beta]_,x_]:=Sinh[\[Alpha]]  Cosh[\[Beta]]  (x+x^-1)- Cosh[\[Alpha]]  Sinh[\[Beta]]  (x-x^-1) ; *)
(*K12minusMc[\[Theta]_,x_]:= Exp[\[Theta]] (x^2-x^-2) 1/2; *)
(*K21minusMc[\[Theta]_,x_]:= Exp[-\[Theta]] (x^2-x^-2) 1/2; *)
(*KminusMc[\[Alpha]_,\[Beta]_,\[Theta]_,x_]:=({*)
(* {K11minusMc[\[Alpha],\[Beta],x], K12minusMc[\[Theta],x]},*)
(* {K21minusMc[\[Theta],x] , K22minusMc[\[Alpha],\[Beta],x]}*)
(*}); (*Kminus*)*)


(* ::Input:: *)
(*K11plusMc[\[Alpha]_,\[Beta]_,x_,q_]:=-Sinh[\[Alpha]]  Cosh[\[Beta]]  (x  q+x^-1  q^-1)+ Cosh[\[Alpha]]  Sinh[\[Beta]]  (x  q-x^-1  q^-1) ;   *)
(*K22plusMc[\[Alpha]_,\[Beta]_,x_,q_]:=-Sinh[\[Alpha]] Cosh[\[Beta]] (x q+x^-1 q^-1)- Cosh[\[Alpha]]  Sinh[\[Beta]]  (x  q-x^-1  q^-1) ;    *)
(*K12plusMc[\[Theta]_,x_,q_]:= -Exp[\[Theta]]  (x^2  q^2-x^-2  q^-2)/2; *)
(*K21plusMc[\[Theta]_,x_,q_]:= -Exp[-\[Theta]]  (x^2 q^2-x^-2 q^-2)/2;*)
(*KplusMc[\[Alpha]_,\[Beta]_,\[Theta]_,x_,q_]:=({*)
(* {K11plusMc[\[Alpha],\[Beta],x,q], K12plusMc[\[Theta],x,q]},*)
(* {K21plusMc[\[Theta],x,q], K22plusMc[\[Alpha],\[Beta],x,q]}*)
(*});  (*Kplus*)*)


(* ::Input:: *)
(*boundaryMonodMc[L_,\[Alpha]1_,\[Beta]1_,\[Theta]1_,\[Alpha]N_,\[Beta]N_,\[Theta]N_,x_,q_]:=(ArrayFlatten[KplusMc[\[Alpha]N,\[Beta]N,\[Theta]N,x,q] \[TensorProduct]IdentityMatrix[2^L]]) . (TbulkMc[L,x,q]) . (ArrayFlatten[KminusMc[\[Alpha]1,\[Beta]1,\[Theta]1,x] \[TensorProduct]IdentityMatrix[2^L]]) . (ThatMc[L,x,q]); (*technically this is not the boundary monodromy matrix rather it is the whole product inside the trace*)*)


(* ::Subsubsection:: *)
(*Taking the trace*)


(* ::Input:: *)
(*(*Since I am working with matrix products rather with the products of tensors I now have to take the trace by hand. Thus the trace of (A	B*)
(*C	D*)
(**)
(*) is A+D such that A and D are operators acting on the hilbert space. The whole matrix (A	B*)
(*C	D*)
(**)
(*) is of size 2^(L+1).2^(L+1), 2^L is the size of the hilbert space on which A,B,C,D act. Multiply it by two which is the size of the auxiliary space.*)
(*To take the trace I just take the first block (A) and the last block (D) of the matrix product resulting in the previous computation and add them together*)*)


(* ::Input:: *)
(*\[CapitalTau]xxzMc[L_,\[Alpha]1_,\[Beta]1_,\[Theta]1_,\[Alpha]N_,\[Beta]N_,\[Theta]N_,x_,q_]:=boundaryMonodMc[L,\[Alpha]1,\[Beta]1,\[Theta]1,\[Alpha]N,\[Beta]N,\[Theta]N,x,q][[1;;2^L,1;;2^L]]+ boundaryMonodMc[L,\[Alpha]1,\[Beta]1,\[Theta]1,\[Alpha]N,\[Beta]N,\[Theta]N,x,q][[2^L+1;;2^(L+1),2^L+1;;2^(L+1)]]; (*Basically the trace computation*)*)


(* ::Input:: *)
(*\[CapitalTau]xxzMc[2,\[Alpha]1,\[Beta]1,\[Theta]1,\[Alpha]N,\[Beta]N,\[Theta]N,4,q] . \[CapitalTau]xxzMc[2,\[Alpha]1,\[Beta]1,\[Theta]1,\[Alpha]N,\[Beta]N,\[Theta]N,5,q] - \[CapitalTau]xxzMc[2,\[Alpha]1,\[Beta]1,\[Theta]1,\[Alpha]N,\[Beta]N,\[Theta]N,5,q] . \[CapitalTau]xxzMc[2,\[Alpha]1,\[Beta]1,\[Theta]1,\[Alpha]N,\[Beta]N,\[Theta]N,4,q] //Simplify//MatrixForm (*Verifying that it commutes for different values of x (don't choose 1 it's a special value)*)*)


(* ::Input:: *)
(*\[CapitalTau]NepoMassive[L_,x_,k_]:=\[CapitalTau]xxzMc[L,0.25+(k-1) 0.3,0.5,0,0.75,-1.2,0,x,Exp[0.3]] ; (*adding the constraint and the values they take in the massive regime*)*)


(* ::Input:: *)
(*QfuncNep[M_,x_,q_]:= \!\( *)
(*\*UnderoverscriptBox[\(\[Sum]\), \(i = 0\), \(M\)]\ \( *)
(*\*SubscriptBox[\(ct\), \(i\)]\ \(( *)
(*\*SuperscriptBox[\(x\), \(2\ i\)]\  + \ *)
(*\*SuperscriptBox[\((x\ q)\), \(\(-\ 2\)\ i\)])\)\)\);(*The Q function*)*)
(*hNep[L_,x_,q_,\[Alpha]1_,\[Beta]1_,\[Alpha]N_,\[Beta]N_]:=- 1/4 ((x q - (x q)^-1)/2)^(2 L) ((x q)^2- (x q)^-2) (x Exp[\[Alpha]1] - (x Exp[\[Alpha]1]) ^-1) (x Exp[\[Beta]1] + (x Exp[\[Beta]1]) ^-1)(x Exp[\[Alpha]N] - (x Exp[\[Alpha]N]) ^-1) (x Exp[\[Beta]N] + (x Exp[\[Beta]N]) ^-1);  (*The Subscript[h, mod] function. Here I remove the denominator and multiply the left hand side equation with the removed denominator. N.B.! this induces a - sign modification in the rhs equation and the TQ relation is now of the form \[CapitalLambda](x)Q(x)(x^2q - 1/(x^2q))=Subscript[h, mod](x)Q(x/q)-Subscript[h, mod](1/xq)Q(xq) initially. Where here our Subscript[h, mod] is defined in the code line above*)*)


(* ::Input:: *)
(*hNepconstraint[L_,x_,k_]:=hNep[L,x,Exp[0.3 ],0.25+(k-1) 0.3,0.5,0.75,-1.2]; (*Evaluation at the constraint*)*)


(* ::Section:: *)
(*Now the McCoy method*)


(* ::Text:: *)
(*Step 1 and 2 implemented directly to get the eigenvectors for specific values of L (N on the paper ) and k and then the eigenvalue functions *)


(* ::Input:: *)
(*eigvectors=Eigenvectors[\[CapitalTau]NepoMassive[3,2,4]];(*Here pick the x value you want (except 0 and 1) they should all lead to the same eigenvectors*)*)


(* ::Input:: *)
(*eigvaluefunc=(\[CapitalTau]NepoMassive[3,x,4] . Transpose[eigvectors[[1]]])[[1]]/(eigvectors[[1]])[[1]]//Expand (*this is our \[CapitalLambda](x) and we have many of those, as many as eigenvectors you get for the transfer matrix which basically is 2^L. To cycle through the different ones, which is necessary to get all the Bethe roots, you should change the i in the eigvectors[[i]]. Cycling through the [[j]] outside and in the denominator won't induce any change as for the same eigenvector the eigenvalue should be the same for all entries of that vector jjust be careful to have the one in the numerator and denominator the same for it to make sense*)*)


(* ::Input:: *)
(*lhstry=eigvaluefunc QfuncNep[3,x,Exp[0.3]] (x^2 Exp[0.3] - x^-2 Exp[-0.3])//Expand (*the left hand side of the TQ relation*)*)


(* ::Input:: *)
(*rhsequ=hNepconstraint[3,x,4] QfuncNep[3,x/Exp[0.3],Exp[0.3]] - hNepconstraint[3,1/(x Exp[0.3]),4] QfuncNep[3,x Exp[0.3],Exp[0.3]] //Expand(*right hand side with the minus sign as mentionned earlier*)*)


(* ::Input:: *)
(*(*We notice that the coefficients of the highest powers of x (and lowest) match aswell as the vanishing of some coefficients is the same in both equations which is great :). Now all is left is to create a system with the remaining coefficients of the powers *)*)


(* ::Section:: *)
(*Basically step 3-4 of the McCoy method. Creating the linear system to ensure the TQ relation (I still need to make this section better )*)


(* ::Input:: *)
(*coefs=Solve[{Coefficient[lhstry,x,18]-Coefficient[rhsequ,x,18]==0,Coefficient[lhstry,x,16]-Coefficient[rhsequ,x,16]==0,Coefficient[lhstry,x,14]-Coefficient[rhsequ,x,14]==0,Coefficient[lhstry,x,12]-Coefficient[rhsequ,x,12]==0,Coefficient[lhstry,x,10]-Coefficient[rhsequ,x,10]==0,Coefficient[lhstry,x,8]-Coefficient[rhsequ,x,8]==0,Coefficient[lhstry,x,6]-Coefficient[rhsequ,x,6]==0,Coefficient[lhstry,x,4]-Coefficient[rhsequ,x,4]==0,Coefficient[lhstry,x,2]-Coefficient[rhsequ,x,2]==0,Coefficient[lhstry,x,0]-Coefficient[rhsequ,x,0]==0,Coefficient[lhstry,x,-2]-Coefficient[rhsequ,x,-2]==0,Coefficient[lhstry,x,-4]-Coefficient[rhsequ,x,-4]==0,Coefficient[lhstry,x,-6]-Coefficient[rhsequ,x,-6]==0,Coefficient[lhstry,x,-8]-Coefficient[rhsequ,x,-8]==0,Coefficient[lhstry,x,-10]-Coefficient[rhsequ,x,-10]==0,Coefficient[lhstry,x,-12]-Coefficient[rhsequ,x,-12]==0,Coefficient[lhstry,x,-14]-Coefficient[rhsequ,x,-14]==0,Coefficient[lhstry,x,-16]-Coefficient[rhsequ,x,-16]==0,Coefficient[lhstry,x,-18]-Coefficient[rhsequ,x,-18]==0},{Subscript[ct, 0],Subscript[ct, 1],Subscript[ct, 2],Subscript[ct, 3]}] (*this could be still made better as most of the construction of the system is done manually. As you see here you have to input the linear equations by hand noticing the highest powers etc etc... and also one should keep track of M since it's the number of coefficients the Q polynomial has. This gives us the values of the coefficients for which this system has solutions thus the values for which the TQ relation holds*)*)


(* ::Input:: *)
(*poltosolve=QfuncNep[3,x,Exp[0.3]]/.Subscript[ct, 1]->coefs[[1,1]][[2]][[2]] /.Subscript[ct, 2]->coefs[[1,2]][[2]][[2]]/.Subscript[ct, 3]->coefs[[1,3]][[2]][[2]]/.Subscript[ct, 0]->1 (*here we basically do step 4 as we are trying to find the zeros of the Q function for the values of the coefficients we found. Here we are free to choose whichever Subscript[ct, 0] (except 0) since it factorizes from the polynomial (as all other coeffs depend on Subscript[ct, 0]) and since we are trying to solve Q(x)=0 the value of Subscript[ct, 0] is not relevant since it factors out*)*)


(* ::Input:: *)
(*sols=Solve[poltosolve==0,x](*here we find the Subscript[x, j]'s which are Subscript[x, j]=e^Subscript[u, j]*)*)


(* ::Input:: *)
(*Log[sols[[All,1]][[All,2]]]+(0.3/2)(*We take the log to find the Bethe roots. The values they put in the tables are the "shifted bethe roots" thus Subscript[u, shift]=Subscript[u, j]+\[Eta]/2 that why we add eta over two. also you can add I Pi/2 for the Subscript[u, 0] they mention*)*)


(* ::Text:: *)
(*To find the other roots you have to cycle through the eigenvectors by changing the [[i]] (numerator and denom), also you can restric the solution to the half positive plane and restrict it's periodicity in the complex plane aswell and thus get rid of all redundent roots it will be more efficient for the search algorithm :) *)


(* ::Input:: *)
(*ComplexListPlot[Log[sols[[All,1]][[All,2]]]+0.3/2]*)
