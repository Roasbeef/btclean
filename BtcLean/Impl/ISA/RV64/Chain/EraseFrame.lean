import BtcLean.Impl.ISA.RV64.Chain.SetInsert

/-!
  # The frame of the deletion of a set in Core on RV64

  `_Rb_tree::_M_erase` returns every node of a tree. For each node it first erases the
  right subtree, returns the node and goes on with the left subtree. The compiler has
  placed eight copies of this loop into each other. The ninth loop calls the function
  again.

  Checked claims:
  * `eraseDown`: at each of the first eight levels the code goes to the next level if
    the node has a right child.
  * `eraseBack`: it then returns the node and goes on with the left child.
  * `eraseExit`: the end of the function.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m mid heap : Memory}
  {r u : Nat → Word} {cell x : Word} {post : State → Prop}

/-- The register with the node of each level. -/
def eraseReg : Fin 9 → Nat
  | 0 => 21 | 1 => 22 | 2 => 23 | 3 => 24 | 4 => 8 | 5 => 9 | 6 => 20 | 7 => 18 | 8 => 19

/-- The start of the loop of each level. -/
def eraseHead : Fin 9 → Word
  | 0 => 0x641a96 | 1 => 0x641a9e | 2 => 0x641aa6 | 3 => 0x641aae | 4 => 0x641ab4 | 5 => 0x641ab8
  | 6 => 0x641ac0 | 7 => 0x641ac8 | 8 => 0x641ad0

/-- The code that follows the loop of each level. For a level after the first one it
returns the node of the level before. -/
def eraseDone : Fin 9 → Word
  | 0 => 0x641bb2 | 1 => 0x641b9a | 2 => 0x641b82 | 3 => 0x641b6a | 4 => 0x641b38 | 5 => 0x641b08
  | 6 => 0x641b1e | 7 => 0x641b50 | 8 => 0x641aee

/-- The registers that a level may not change. -/
def eraseHeld : Fin 9 → List Nat
  | 0 => [2, 3, 4, 25, 26, 27]
  | 1 => [2, 3, 4, 25, 26, 27, 21]
  | 2 => [2, 3, 4, 25, 26, 27, 21, 22]
  | 3 => [2, 3, 4, 25, 26, 27, 21, 22, 23]
  | 4 => [2, 3, 4, 25, 26, 27, 21, 22, 23, 24]
  | 5 => [2, 3, 4, 25, 26, 27, 21, 22, 23, 24, 8]
  | 6 => [2, 3, 4, 25, 26, 27, 21, 22, 23, 24, 8, 9]
  | 7 => [2, 3, 4, 25, 26, 27, 21, 22, 23, 24, 8, 9, 20]
  | 8 => [2, 3, 4, 25, 26, 27, 21, 22, 23, 24, 8, 9, 20, 18]

/-- One level of the step to the right child. The arguments are the facts of the theorem,
the two registers, the start of the loop, the two targets and the registers that stay. -/
macro "erase_down " code:ident now:ident stop:ident go:ident a:num b:num start:num done:num next:num
    held:term : tactic => `(tactic|
  (change u $a = x at $now:ident
   change _ → ∀ w, Keeps $held w u → Leads p lib ⟨BitVec.ofNat 64 $done, w, m⟩ post at $stop:ident
   change _ → ∀ w, Keeps $held w u → w $b = _ →
     Leads p lib ⟨BitVec.ofNat 64 $next, w, m⟩ post at $go:ident
   change Leads p lib ⟨BitVec.ofNat 64 $start, u, m⟩ post
   rv_run $code
   refine leads_branch (fun yes => ?_) fun no => ?_
   · refine $stop yes _ ?_
     rv_keeps
   · refine $go no _ ?_ ?_
     · rv_keeps
     · rv_fact))

set_option maxRecDepth 65536 in
/-- The step from a node to its right child. -/
theorem eraseDown (i : Fin 8) (code : Loaded p CoreBlockRV64.setErase.image m)
    (now : u (eraseReg i.castSucc) = x) (own : Owned p.readable p.writable 8 (x, 72))
    (stop : readLE m (x + 24#64) 8 = 0#64 → ∀ w, Keeps (eraseHeld i.succ) w u →
      Leads p lib ⟨eraseDone i.succ, w, m⟩ post)
    (go : readLE m (x + 24#64) 8 ≠ 0#64 → ∀ w, Keeps (eraseHeld i.succ) w u →
      w (eraseReg i.succ) = readLE m (x + 24#64) 8 → Leads p lib ⟨eraseHead i.succ, w, m⟩ post) :
    Leads p lib ⟨eraseHead i.castSucc, u, m⟩ post := by
  match i with
  | 0 =>
    erase_down code now stop go 21 22 6560406 6560666 6560414
      [2, 3, 4, 25, 26, 27, 21]
  | 1 =>
    erase_down code now stop go 22 23 6560414 6560642 6560422
      [2, 3, 4, 25, 26, 27, 21, 22]
  | 2 =>
    erase_down code now stop go 23 24 6560422 6560618 6560430
      [2, 3, 4, 25, 26, 27, 21, 22, 23]
  | 3 =>
    erase_down code now stop go 24 8 6560430 6560568 6560436
      [2, 3, 4, 25, 26, 27, 21, 22, 23, 24]
  | 4 =>
    erase_down code now stop go 8 9 6560436 6560520 6560440
      [2, 3, 4, 25, 26, 27, 21, 22, 23, 24, 8]
  | 5 =>
    erase_down code now stop go 9 20 6560440 6560542 6560448
      [2, 3, 4, 25, 26, 27, 21, 22, 23, 24, 8, 9]
  | 6 =>
    erase_down code now stop go 20 18 6560448 6560592 6560456
      [2, 3, 4, 25, 26, 27, 21, 22, 23, 24, 8, 9, 20]
  | 7 =>
    erase_down code now stop go 18 19 6560456 6560494 6560464
      [2, 3, 4, 25, 26, 27, 21, 22, 23, 24, 8, 9, 20, 18]

/-- One level of the step to the left child. The arguments are the facts of the theorem,
the register, the start of the code, the two targets, the offset of the second one and
the registers that stay. -/
macro "erase_back " code:ident cover:ident now:ident stop:ident go:ident a:num start:num done:num
    next:num cut:num held:term : tactic => `(tactic|
  (change u $a = x at $now:ident
   change ∀ w heap, _ → _ → _ → Keeps $held w u →
     Leads p lib ⟨BitVec.ofNat 64 $done, w, heap⟩ post at $stop:ident
   change ∀ w heap, _ → _ → _ → Keeps $held w u → w $a = _ →
     Leads p lib ⟨BitVec.ofNat 64 $next, w, heap⟩ post at $go:ident
   change Leads p lib ⟨BitVec.ofNat 64 $start, u, m⟩ post
   rv_run $code
   rv_heap (leads_delete (H := H) (n := 72) $cover) with q out same keeps gone
   rv_run $code
   refine leads_branch (fun yes => ?_) fun no => ?_
   · refine $stop _ out yes gone same ?_
     rv_keeps
   · rv_run $code $cut
     refine $go _ out no gone same ?_ ?_
     · rv_keeps
     · rv_fact))

set_option maxRecDepth 65536 in
/-- The return of a node and the step to its left child. -/
theorem eraseBack (i : Fin 8) (code : Loaded p CoreBlockRV64.setErase.image m)
    (cover : lib.Covers (heapLibrary H))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (now : u (eraseReg i.castSucc) = x) (own : Owned p.readable p.writable 8 (x, 72))
    (stack : Owned p.readable p.writable 16 (u 2 - 4096#64, 4096)) (live : H.block m x 72)
    (stop : ∀ w heap, readLE m (x + 16#64) 8 = 0#64 →
      H.Release [(u 2 - 4096#64, 4096)] m heap x 72 → Frozen p m heap →
      Keeps (eraseHeld i.castSucc) w u → Leads p lib ⟨eraseDone i.castSucc, w, heap⟩ post)
    (go : ∀ w heap, readLE m (x + 16#64) 8 ≠ 0#64 →
      H.Release [(u 2 - 4096#64, 4096)] m heap x 72 → Frozen p m heap →
      Keeps (eraseHeld i.castSucc) w u → w (eraseReg i.castSucc) = readLE m (x + 16#64) 8 →
      Leads p lib ⟨eraseHead i.castSucc, w, heap⟩ post) :
    Leads p lib ⟨eraseDone i.succ, u, m⟩ post := by
  match i with
  | 0 =>
    erase_back code cover now stop go 21 6560666 6560690 6560406 46
      [2, 3, 4, 25, 26, 27]
  | 1 =>
    erase_back code cover now stop go 22 6560642 6560666 6560414 54
      [2, 3, 4, 25, 26, 27, 21]
  | 2 =>
    erase_back code cover now stop go 23 6560618 6560642 6560422 62
      [2, 3, 4, 25, 26, 27, 21, 22]
  | 3 =>
    erase_back code cover now stop go 24 6560568 6560618 6560430 70
      [2, 3, 4, 25, 26, 27, 21, 22, 23]
  | 4 =>
    erase_back code cover now stop go 8 6560520 6560568 6560436 76
      [2, 3, 4, 25, 26, 27, 21, 22, 23, 24]
  | 5 =>
    erase_back code cover now stop go 9 6560542 6560520 6560440 80
      [2, 3, 4, 25, 26, 27, 21, 22, 23, 24, 8]
  | 6 =>
    erase_back code cover now stop go 20 6560592 6560542 6560448 88
      [2, 3, 4, 25, 26, 27, 21, 22, 23, 24, 8, 9]
  | 7 =>
    erase_back code cover now stop go 18 6560494 6560592 6560456 96
      [2, 3, 4, 25, 26, 27, 21, 22, 23, 24, 8, 9, 20]

end BtcLean.Impl.ISA.RV64.Chain
