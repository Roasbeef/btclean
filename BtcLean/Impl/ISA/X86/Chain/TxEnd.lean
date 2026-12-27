import BtcLean.Impl.ISA.RV64.Chain.TxEnd
import BtcLean.Impl.ISA.X86.Chain.SetErase
import BtcLean.Impl.ISA.X86.Chain.TxNull
import BtcLean.Impl.ISA.X86.Chain.TxSet

/-!
  # The end of CheckTransaction in Core on x86-64

  Checked claim:
  * `txDrop`: the function deletes the set and returns.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since SetAt Shape nodes taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m heap : Memory}
  {r u : Nat → Word} {fs v : Word} {tx : Tx} {g : Flags} {post : State → Prop} {t : Shape}
  {key : Word → OutPoint} {c : Nat} {R : List (Word × Nat)}

set_option maxRecDepth 65536 in
/-- The deletion of the set and the return. -/
theorem txDrop (host : Host p lib fs) (heaps : lib.Covers (heapLibrary (native H)))
    (site : TxSite p H tx r m) (saved : InsertSaved p fs r m heap)
    (u4 : u 4 = r 4 - 264#64) (df : Forward u) (u13 : u 13 = v)
    (set : SetAt (user p) H (r 4 - 208#64) t key m heap) (before : Since H [] R c m heap)
    (small : t.list.length + 1 < 2 ^ 18)
    (next : ∀ q g fin, q 0 = (v.setWidth 32).setWidth 64 → q 4 = r 4 + 8#64 →
      Keeps Wide.saved q r → Forward q →
      Since H (nodes t.list) [(r 4 - 4824#64, 4560)] 0 heap fin →
      Leads p lib ⟨readLE m (r 4) 8, q, g, fin, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 1522#64, u, g, heap, fs⟩ post := by
  have stack := site.stack
  have stackTaken := site.stackTaken
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code := saved.code
  have code' := code .checkTransaction
  obtain ⟨x, root⟩ : ∃ x, readLE heap (r 4 - 208#64 + 8#64) 8 = x := ⟨_, rfl⟩
  have root' : readLE heap (r 4 - 200#64) 8 = x := by x_fact
  x_run code' 1038
  refine leads_pause (known := fun mid => Changes [(r 4 - 272#64, 8)] heap mid ∧
    readLE mid (r 4 - 272#64) 8 = 8518796#64 ∧ readLE mid (r 4 - 208#64 + 8#64) 8 = x ∧
    InsertSaved p fs r m mid)
    ⟨by region, by x_fact, by x_fact, ?_⟩ ?_
  · obtain ⟨_, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
    constructor <;> x_fact
  clear code' code saved root root'
  rintro mid ⟨stores, back, root, saved⟩
  have code := saved.code
  have pushed : Since H [] [(r 4 - 272#64, 8)] 0 heap mid := .changes stores (by
    simpa using before.owned (taken_part stackTaken (by region)))
  have set := set.since (before.owned set.taken) pushed
    (by simpa using taken_part stackTaken (by region)) (by simpa using by region)
  have before : Since H [] ((r 4 - 272#64, 8) :: R) (c + 0) m mid :=
    (before.parts fun q mem => ⟨q, .tail _ mem, .refl⟩).before pushed
      fun q mem => ⟨q, List.mem_singleton.mp mem ▸ .head _, .refl⟩
  have low : r 4 - 272#64 - 4552#64 = r 4 - 4824#64 := by
    rw [BitVec.sub_sub]
    rfl
  have call (w : Nat → Word) (g : Flags) (w4 : w 4 = r 4 + 18446744073709551344#64)
      (w7 : w 7 = x) (df : Forward w) :
      Leads p lib ⟨coreAMD64SetEraseBase, w, g, mid, fs⟩
        (Handed H ⟨coreAMD64SetEraseBase, w, g, mid, fs⟩
          (nodes t.list ++ [(r 4 - 4824#64, 4552)]) fun _ fin =>
            Since H (nodes t.list) [(r 4 - 4824#64, 4552)] 0 mid fin) := by
    replace w4 : w 4 = r 4 - 272#64 := w4.trans (by bv_omega)
    have := leads_setErase (r := w) (f := g) host code heaps (by rw [w4, back, Canonical]; decide)
      df set before (w7.trans root.symm) (by rw [w4, low]; region) (by rw [w4]; region)
      (by rw [w4, low]; exact taken_part stackTaken (by region)) small
    rwa [w4, low] at this
  x_heap (fun four seven df => call _ _ four seven df) with q' out same keeps step
  rw [show r 4 + 18446744073709546792#64 = r 4 - 4824#64 by bv_omega] at step
  have off : Apart (r 4 - 4824#64, 4552) (r 4 - 64#64, 72) := by region
  have frame : Copy mid out (r 4 - 64#64) (r 4 - 64#64) 72 := fun _ lt =>
    step.keeps.byte (before.owned (taken_part stackTaken (by region))) (fun s mem => by
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
        exact (set.gap (taken_part stackTaken (by region)) inside).symm.reads
      · rw [List.mem_singleton.mp mem]
        exact off.reads) lt
  replace saved := saved.copied host same frame
  have code' := saved.code .checkTransaction
  x_run code' 1038
  refine txExit host site saved (by x_fact) (by x_fact) fun q g q0 q4 all df =>
    next q g _ (q0.trans ?_) q4 all df ?_
  · rw [show q' 13 = v by x_fact]
  · refine (pushed.parts (T := [(r 4 - 4824#64, 4560)]) (by simpa using by region)).before step
      (by simpa using by region)

end BtcLean.Impl.ISA.X86.Chain
