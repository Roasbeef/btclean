import BtcLean.Impl.ISA.RV64.ObjectStore
import BtcLean.Impl.ISA.RV64.TaprootAnnexed
import BtcLean.Impl.ISA.RV64.TaprootChoice

/-!
  # The return of the annex option on RV64

  The closure stores the slice of the new hash in the options object.

  Checked claims:
  * The other fields of the object keep their values.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The fields of the options object that belong to the extension. -/
abbrev spared (m : Memory) (q : Word) : Fields :=
  [(0, 1, readLE m (q + word 0) 1), (32, 8, readLE m (q + word 32) 8),
    (40, 8, readLE m (q + word 40) 8), (48, 8, readLE m (q + word 48) 8),
    (56, 1, readLE m (q + word 56) 1), (60, 4, readLE m (q + word 60) 4)]

variable {p : Permissions} {H : GoHeap} {sp g q link d : Word} {depth cost : Nat}
  {I : Word → Prop} {start : Memory} {s : State} {script : Bool} {l : Fields} {A : StackArea}

/-- The closure stores the slice and returns. -/
theorem annexReturn
    (h : ReadyIn 112 annexArea p H sp g depth I start start ((annexed script).1 + 96) l cost s)
    (code : Linked p I start (annexed script)) (linkAt : (0, 8, link) ∈ l) (objAt : (96, 8, q) ∈ l)
    (even : link &&& ~~~1 = link) (own : GoOwned p H A I q 64 s.mem) (align : q.toNat % 8 = 0)
    (apart : DisjointRead q 64 sp 8) (quiet : Quiet p I start) (hash : s.regs 10 = d)
    (size : s.regs 11 = 32) (room : s.regs 12 = 32) :
    CheckedArrives p s fun t => t.pc = link ∧ t.regs 2 = sp + 88 ∧ t.regs 27 = g ∧
      Filled q 64 s.mem ((8, 8, d) :: (24, 8, 32) :: (16, 8, 32) :: spared s.mem q) t.mem := by
  refine from_pc h.pc ?_
  have frame := h.locals.frame
  have text := code.now frame
  have ex := code.1
  have fill : Filled q 64 s.mem (spared s.mem q) s.mem := by
    refine ⟨.refl, ?_, ?_⟩ <;> intro f mem <;>
      simp only [spared, List.mem_cons, List.not_mem_nil, or_false] at mem <;>
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | simp
  have objCell : readLE s.mem (sp + 96) 8 = q := h.know (96, 8, _) objAt
  have base : sp + word 0 = sp := BitVec.add_zero _
  have linkCell : readLE s.mem sp 8 = link := by
    have known := h.know (0, 8, _) linkAt
    dsimp only at known
    rwa [base] at known
  have linkGet : DataAccess p.readable sp 8 := by
    have got := h.get (q := word 0) (k := 8) (by decide)
    rwa [base] at got
  cases script <;>
  · dsimp only [annexed, Bool.false_eq_true, ↓reduceIte] at text ex code ⊢
    rv_window text ex
    simp only [h.stack, objCell, size]
    refine ⟨h.get (by decide), fill.put (x := 32) own align code.2.1 text 16 8 (by decide)
      (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m1 fill text => ?_⟩
    rv_window text ex
    simp only [room]
    refine fill.put (x := 32) own align code.2.1 text 24 8 (by decide)
      (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m2 fill text => ?_
    have off : readLE m2 btcdRV64Barrier 4 = 0 :=
      (fill.writes.read (own.spare (quiet.1.mono fun _ h => h.2))).trans
        ((frame.read (quiet.1.mono fun _ h => h.2)).trans quiet.2)
    rv_window text ex
    first
      | rw [show btcdRV64KeyPathWithAnnexBase + (8212586#64 + -1570) = btcdRV64Barrier by decide]
      | rw [show btcdRV64ScriptPathWithAnnexBase + 8209840#64 = btcdRV64Barrier by decide]
    refine ⟨⟨by decide, quiet.1.mono fun _ h => h.1⟩, ?_⟩
    rw [off, ite_eq_left (by decide)]
    rv_window text ex
    simp only [hash]
    refine fill.put (x := d) own align code.2.1 text 8 8 (by decide)
      (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m3 fill text => ?_
    have back : readLE m3 sp 8 = link := (fill.writes.read (.single apart)).trans linkCell
    rv_window text ex
    simp only [h.stack, back]
    exact ⟨linkGet, even, trivial, h.thread, fill⟩

end BtcLean.Impl.ISA.RV64.Taproot
