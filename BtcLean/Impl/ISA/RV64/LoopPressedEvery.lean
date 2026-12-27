import BtcLean.Impl.ISA.RV64.LoopPressedData

/-!
  # Every pushing opcode with more than 1,000 items on RV64

  Checked claims:
  * If an opcode can add an item, then the dispatcher returns from it and leaves
    an error or more than 1,000 items.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

private theorem sorted : ∀ i : Fin 256, adds (UInt8.ofNat i) = 0 ∨ i.1 ≤ 78 ∨ i.1 = 79 ∨
    (81 ≤ i.1 ∧ i.1 ≤ 96) ∨ i.1 = 115 ∨ i.1 = 116 ∨ i.1 = 125 ∨ i.1 = 130 ∨ i.1 = 110 ∨
      i.1 = 111 ∨ i.1 = 118 ∨ i.1 = 112 ∨ i.1 = 120 := by decide +kernel

variable {j : Job} {lib : Library} {depth cost d : Nat}

/-- The dispatcher returns from every opcode that can add an item. -/
theorem pressed_every (h : PressNeeds j lib depth cost d) {op : UInt8} (some' : adds op ≠ 0) :
    Presses (j.under 104) lib btcdRV64DispatchOpcodeBase dispatchArgs op := by
  have one {n : Nat} (small : n < 256) (eq : op.toNat = n) : op = UInt8.ofNat n := by
    rw [← eq, UInt8.ofNat_toNat]
  have known := fun I m x => LoopImage.dispatches (G := h.ground I m) (h.image I m x)
  have which := (sorted ⟨op.toNat, op.toNat_lt⟩).resolve_left (by rwa [UInt8.ofNat_toNat])
  dsimp only at which
  have call {off : Nat} {fn : Word} (site : (op.toNat, off, fn) ∈ opcodeSites)
      (run : Presses j lib fn opcodeArgs op) :=
    pressed_call known (opcode_site site).1 (opcode_site (j := j) site).2 run
  have method {off k : Nat} {fn : Word} (site : (op.toNat, k, off, fn) ∈ stackSites)
      (run : Presses j lib fn (stackArgs k) op) :=
    pressed_call known (stack_site site).1 (stack_site (j := j) site).2 run
  rcases which with low | eq | mid | eq | eq | eq | eq | eq | eq | eq | eq | eq
  · exact pressed_data h low
  · intro v J s same e
    have name : v.op = 79 := same.trans (one (by decide) eq)
    exact pressed_number (j := j) (i := -1) (back := 424) h (by decide)
      (by rw [name]; decide +kernel) (by decide) (by decide +kernel) (fun r m spot =>
        negative_go (known _ _ spot.crammed.extra).code spot.poised.holds.engine.read
          (spot.regs.same (by rw [name]; decide) (by rw [name]; decide)).1) e
  · intro v J s same e
    subst same
    exact pressed_number (j := j) (i := (v.op.toNat : Int) - 0x50) (back := 482) h (by omega)
      (small_leaf mid.1 mid.2) (by decide) (by decide +kernel) (fun r m spot =>
        small_go (known _ _ spot.crammed.extra).code spot.poised.holds.engine.read
          (spot.regs.same (by rintro e; rw [e] at mid; simp at mid)
            (by rintro e; rw [e] at mid; simp at mid)).1 mid.1 mid.2
          (spot.regs.small mid.1 mid.2)) e
  · exact call (off := 1198) (by rw [eq]; decide +kernel) (if_dup_presses h op)
  · intro v J s same e
    have name : v.op = 116 := same.trans (one (by decide) eq)
    have few : v.st.stack.length < 2 ^ 31 := by
      obtain ⟨items, bytes, stack⟩ := e.poised.holds.stack
      have one : items.length ≤ j.pl.rows := stack.2.1
      have := e.crammed.size.2
      change j.pl.rows < _ at this
      rw [bytes, List.length_map]
      omega
    refine pressed_number (j := j) (off := 1240) (i := v.st.stack.length) (back := 1258) h
      (by omega) (by rw [name]; decide +kernel) (by decide) (by decide +kernel)
      (fun r m spot => ?_) e
    have engine := spot.poised.holds.engine
    refine depth_go (known _ _ spot.crammed.extra).code engine.read engine.lined.1
      (spot.regs.same (by rw [name]; decide) (by rw [name]; decide)).1 ?_ few
    obtain ⟨items, bytes, stack⟩ := spot.poised.holds.stack
    rw [bytes, List.length_map]
    exact stack.1
  · rw [one (by decide) eq]
    exact pressed_call known tuck_site tuck_resumes (tuck_presses h _)
  · exact call (off := 1570) (by rw [eq]; decide +kernel) (size_presses h op)
  · exact method (off := 1014) (k := 2) (by rw [eq]; decide +kernel)
      (dup_presses h (by decide) (by decide) op)
  · exact method (off := 1038) (k := 3) (by rw [eq]; decide +kernel)
      (dup_presses h (by decide) (by decide) op)
  · exact method (off := 1364) (k := 1) (by rw [eq]; decide +kernel)
      (dup_presses h (by decide) (by decide) op)
  · exact method (off := 1118) (k := 2) (by rw [eq]; decide +kernel)
      (over_presses h (by decide) (by decide) op)
  · exact method (off := 1340) (k := 1) (by rw [eq]; decide +kernel)
      (over_presses h (by decide) (by decide) op)

end BtcLean.Impl.ISA.RV64.Loop
