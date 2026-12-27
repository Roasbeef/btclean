import BtcLean.Impl.ISA.RV64.Chain.EraseNodes
import BtcLean.Impl.ISA.RV64.Chain.SinceAfter
import BtcLean.Impl.ISA.X86.Chain.SetInsert

/-!
  # The frame of the deletion of a set in Core on x86-64

  `_Rb_tree::_M_erase` returns every node of a tree. For each node it first erases the
  right subtree, returns the node and goes on with the left subtree. The compiler has
  placed eight copies of this loop into each other. The ninth loop calls the function
  again. The first two levels keep their nodes on the stack, the others in registers.

  Checked claims:
  * `eraseDown`: at each of the first eight levels the code goes to the next level if
    the node has a right child.
  * `eraseBack`: it then returns the node and goes on with the left child.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (Since Later taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m mid heap out : Memory}
  {r u v w : Nat → Word} {fs x sp : Word} {g : Flags} {post : State → Prop} {i k : Nat}

/-- The place with the node of each level. -/
def eraseSlot (u : Nat → Word) (m : Memory) : Nat → Word
  | 0 => readLE m (u 4 + 16#64) 8 | 1 => readLE m (u 4 + 8#64) 8 | 2 => u 14 | 3 => u 15
  | 4 => u 3 | 5 => u 12 | 6 => u 5 | 7 => u 2 | _ => u 13

/-- The start of the loop of each level. -/
def eraseHead : Fin 9 → Word
  | 0 => 0x81f4cc | 1 => 0x81f4e3 | 2 => 0x81f4f5 | 3 => 0x81f502 | 4 => 0x81f50f | 5 => 0x81f518
  | 6 => 0x81f522 | 7 => 0x81f52f | 8 => 0x81f538

/-- The code that follows the loop of each level. For a level after the first one it
returns the node of the level before. -/
def eraseDone : Fin 9 → Word
  | 0 => 0x81f66a | 1 => 0x81f648 | 2 => 0x81f626 | 3 => 0x81f608 | 4 => 0x81f5bf | 5 => 0x81f57c
  | 6 => 0x81f5a0 | 7 => 0x81f5e0 | 8 => 0x81f561

/-- The first `k` levels keep their nodes. -/
def SameSlots : Nat → (Nat → Word) → Memory → (Nat → Word) → Memory → Prop
  | 0, _, _, _, _ => True
  | k + 1, w, heap, u, m => SameSlots k w heap u m ∧ eraseSlot w heap k = eraseSlot u m k

/-- The first `k` levels, the stack pointer and the direction flag are the same. -/
def SameLevels (k : Nat) (w : Nat → Word) (heap : Memory) (u : Nat → Word) (m : Memory) : Prop :=
  w 4 = u 4 ∧ Forward w ∧ SameSlots k w heap u m

/-- Two steps in a row. -/
theorem SameSlots.trans (one : SameSlots k w heap v mid) (two : SameSlots k v mid u m) :
    SameSlots k w heap u m := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨ih one.1 two.1, one.2.trans two.2⟩

/-- Two steps in a row. -/
theorem SameLevels.trans (one : SameLevels k w heap v mid) (two : SameLevels k v mid u m) :
    SameLevels k w heap u m :=
  ⟨one.1.trans two.1, one.2.1, one.2.2.trans two.2.2⟩

/-- Fewer levels. -/
theorem SameLevels.less (h : SameLevels (k + 1) w heap u m) : SameLevels k w heap u m :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- A step that writes only the frame. -/
theorem since_frame {S : Word × Nat} (stores : Changes [(sp - 8#64, 40)] m heap)
    (own : H.Owned m S.1 S.2) (part : Part (sp - 8#64, 40) S) : Since H [] [S] 0 m heap :=
  (Since.changes stores (by simpa using taken_part own part)).parts
    (List.forall_mem_singleton.mpr ⟨S, .head _, part⟩)

/-- A returned node with stores to the frame before and after. -/
theorem since_return {S : Word × Nat} (stores : Changes [(sp - 8#64, 40)] m mid)
    (own : H.Owned m S.1 S.2) (part : Part (sp - 8#64, 40) S)
    (inside : Part (sp - 4104#64, 4096) S) (clear : Apart S (x, 72))
    (gone : H.Release [(sp - 4104#64, 4096)] mid out x 72)
    (after : Changes [(sp - 8#64, 40)] out heap) : Since H [(x, 72)] [S] 0 m heap := by
  have first := since_frame stores own part
  have back : Since H [(x, 72)] [S] 0 mid out :=
    (Since.release gone).parts (List.forall_mem_singleton.mpr ⟨S, .head _, inside⟩)
  have still : H.Owned out S.1 S.2 := fun j lt => back.used _ (first.owned own j lt)
    (List.forall_mem_singleton.mpr (Nat.not_lt.mp fun hit => clear _ (hits_offset lt) hit))
  have last := since_frame (S := S) after still part
  exact (first.before back fun q mem => ⟨q, mem, .refl⟩).after last fun q mem =>
    .inl ⟨q, mem, .refl⟩

/-- The slots of the frame survive the return of a node. -/
theorem return_copy (stores : Changes [(sp - 8#64, 40)] m mid)
    (stack : Owned (reads p) (writes p) 16 (sp - 4112#64, 4144))
    (own : H.Owned m (sp - 4112#64) 4144) (clear : Apart (sp - 4112#64, 4144) (x, 72))
    (gone : H.Release [(sp - 4104#64, 4096)] mid out x 72) : Copy mid out sp sp 32 := by
  have first := since_frame (S := (sp - 4112#64, 4144)) stores own (by region)
  have mine : H.Owned mid sp 32 := taken_part (first.owned own) (by region)
  refine fun j lt => gone.keeps.byte mine (fun q mem => ?_) lt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact ((clear.mono (by region) : Apart (sp, 32) (x, 72)).symm).reads
  · exact (by region : Apart (sp - 4104#64, 4096) (sp, 32)).reads

/-- One level of the step to the right child. The arguments are the facts of the theorem, the
next level, the start of the loop and the two targets. -/
macro "erase_down " code:ident later:ident stop:ident go:ident level:num start:num done:num
    next:num : tactic =>
  `(tactic|
  (change Leads p lib ⟨BitVec.ofNat 64 $start, u, g, m, fs⟩ post
   x_run $code
   refine leads_branch (fun yes => ?_) fun no => ?_
   · refine $stop yes _ _ _ (by region) $later ⟨by x_fact, by x_fact, ?_⟩
     repeat' first | trivial | apply And.intro
     all_goals
       dsimp only [eraseSlot]
       x_fact
   · refine $go no _ _ _ (by region) $later ⟨by x_fact, by x_fact, ?_⟩ ?_
     · repeat' first | trivial | apply And.intro
       all_goals
         dsimp only [eraseSlot]
         x_fact
     · change eraseSlot _ _ $level = _
       dsimp only [eraseSlot]
       x_fact))

set_option maxRecDepth 65536 in
/-- The step from a node to its right child. -/
theorem eraseDown (i : Fin 8) (host : Host p lib fs)
    (code : Loaded p CoreBlockAMD64.setErase.image m) (df : Forward u)
    (stack : Owned (reads p) (writes p) 16 (u 4 - 4112#64, 4144)) (now : eraseSlot u m i = x)
    (own : Owned (reads p) (writes p) 8 (x, 72)) (clear : Apart (u 4 - 4112#64, 4144) (x, 72))
    (stop : readLE m (x + 24#64) 8 = 0#64 → ∀ w g heap, Changes [(u 4 - 8#64, 40)] m heap →
      Later (user p) m heap → SameLevels (i + 1) w heap u m →
      Leads p lib ⟨eraseDone i.succ, w, g, heap, fs⟩ post)
    (go : readLE m (x + 24#64) 8 ≠ 0#64 → ∀ w g heap, Changes [(u 4 - 8#64, 40)] m heap →
      Later (user p) m heap → SameLevels (i + 1) w heap u m →
      eraseSlot w heap (i + 1) = readLE m (x + 24#64) 8 →
      Leads p lib ⟨eraseHead i.succ, w, g, heap, fs⟩ post) :
    Leads p lib ⟨eraseHead i.castSucc, u, g, m, fs⟩ post := by
  have keep := host.keep
  have later : Later (user p) m m := .refl
  match i with
  | 0 =>
    change readLE m (u 4 + 16#64) 8 = x at now
    erase_down code later stop go 1 8516812 8517192 8516835
  | 1 =>
    change readLE m (u 4 + 8#64) 8 = x at now
    erase_down code later stop go 2 8516835 8517158 8516853
  | 2 =>
    change u 14 = x at now
    erase_down code later stop go 3 8516853 8517128 8516866
  | 3 =>
    change u 15 = x at now
    erase_down code later stop go 4 8516866 8517055 8516879
  | 4 =>
    change u 3 = x at now
    erase_down code later stop go 5 8516879 8516988 8516888
  | 5 =>
    change u 12 = x at now
    erase_down code later stop go 6 8516888 8517024 8516898
  | 6 =>
    change u 5 = x at now
    erase_down code later stop go 7 8516898 8517088 8516911
  | 7 =>
    change u 2 = x at now
    erase_down code later stop go 8 8516911 8516961 8516920

/-- One level of the step to the left child. The arguments are the facts of the theorem, the
level, the start of the code and the offset of the loop. -/
macro "erase_back " code:ident cover:ident live:ident nonzero:ident taken:ident stop:ident
    go:ident level:num start:num cut:num : tactic =>
  `(tactic|
  (change Leads p lib ⟨BitVec.ofNat 64 $start, u, g, m, fs⟩ post
   x_run $code
   x_heap (leads_delete (H := H) (n := 72) $cover (block := by
     refine (since_frame (sp := u 4) (S := (u 4 - 4112#64, 4144)) ?_ $taken (by region)).blocks
       x 72 (by decide) $nonzero $live (by simp)
     region)) with q out same keeps gone
   rw [show u 4 + 18446744073709547512#64 = u 4 - 4104#64 by bv_omega] at gone
   have frame := return_copy (sp := u 4) (m := m) (by region) (by assumption) $taken
     (by assumption) gone
   have back := fun fin => since_return (S := (u 4 - 4112#64, 4144)) (heap := fin) (sp := u 4)
     (m := m) (by region) $taken (by region) (by region) (by assumption) gone
   x_run $code
   refine leads_branch (fun yes => ?_) fun no => ?_
   · refine $stop yes _ _ _ (back _ (by region)) (by assumption) ⟨by x_fact, by x_fact, ?_⟩
     repeat' first | trivial | apply And.intro
     all_goals
       dsimp only [eraseSlot]
       x_fact
   · x_run $code $cut
     refine $go no _ _ _ (back _ (by region)) (by assumption) ⟨by x_fact, by x_fact, ?_⟩ ?_
     · repeat' first | trivial | apply And.intro
       all_goals
         dsimp only [eraseSlot]
         x_fact
     · change eraseSlot _ _ $level = _
       dsimp only [eraseSlot]
       x_fact))

set_option maxRecDepth 65536 in
/-- The return of a node and the step to its left child. -/
theorem eraseBack (i : Fin 8) (host : Host p lib fs)
    (code : Loaded p CoreBlockAMD64.setErase.image m)
    (cover : lib.Covers (heapLibrary (native H))) (df : Forward u)
    (stack : Owned (reads p) (writes p) 16 (u 4 - 4112#64, 4144)) (now : eraseSlot u m i = x)
    (own : Owned (reads p) (writes p) 8 (x, 72)) (clear : Apart (u 4 - 4112#64, 4144) (x, 72))
    (taken : H.Owned m (u 4 - 4112#64) 4144) (live : H.block m x 72) (nonzero : x ≠ 0#64)
    (stop : readLE m (x + 16#64) 8 = 0#64 → ∀ w g heap,
      Since H [(x, 72)] [(u 4 - 4112#64, 4144)] 0 m heap → Later (user p) m heap →
      SameLevels i w heap u m → Leads p lib ⟨eraseDone i.castSucc, w, g, heap, fs⟩ post)
    (go : readLE m (x + 16#64) 8 ≠ 0#64 → ∀ w g heap,
      Since H [(x, 72)] [(u 4 - 4112#64, 4144)] 0 m heap → Later (user p) m heap →
      SameLevels i w heap u m → eraseSlot w heap i = readLE m (x + 16#64) 8 →
      Leads p lib ⟨eraseHead i.castSucc, w, g, heap, fs⟩ post) :
    Leads p lib ⟨eraseDone i.succ, u, g, m, fs⟩ post := by
  have keep := host.keep
  have later : Later (user p) m m := .refl
  match i with
  | 0 =>
    change readLE m (u 4 + 16#64) 8 = x at now
    erase_back code cover live nonzero taken stop go 0 8517192 44
  | 1 =>
    change readLE m (u 4 + 8#64) 8 = x at now
    erase_back code cover live nonzero taken stop go 1 8517158 67
  | 2 =>
    change u 14 = x at now
    erase_back code cover live nonzero taken stop go 2 8517128 85
  | 3 =>
    change u 15 = x at now
    erase_back code cover live nonzero taken stop go 3 8517055 98
  | 4 =>
    change u 3 = x at now
    erase_back code cover live nonzero taken stop go 4 8516988 111
  | 5 =>
    change u 12 = x at now
    erase_back code cover live nonzero taken stop go 5 8517024 120
  | 6 =>
    change u 5 = x at now
    erase_back code cover live nonzero taken stop go 6 8517088 130
  | 7 =>
    change u 2 = x at now
    erase_back code cover live nonzero taken stop go 7 8516961 143

end BtcLean.Impl.ISA.X86.Chain
