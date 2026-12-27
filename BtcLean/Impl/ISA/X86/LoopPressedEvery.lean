import BtcLean.Impl.ISA.X86.LoopPressedData

/-!
  # Every pushing opcode with more than 1,000 items on x86-64

  Checked claims:
  * If an opcode can add an item, then the dispatcher returns from it and leaves
    an error or more than 1,000 items.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

private theorem sorted : ∀ i : Fin 256, adds (UInt8.ofNat i) = 0 ∨ i.1 ≤ 78 ∨ i.1 = 79 ∨
    (81 ≤ i.1 ∧ i.1 ≤ 96) ∨ i.1 = 115 ∨ i.1 = 116 ∨ i.1 = 125 ∨ i.1 = 130 ∨ i.1 = 110 ∨
      i.1 = 111 ∨ i.1 = 118 ∨ i.1 = 112 ∨ i.1 = 120 := by decide +kernel

variable {j : Job} {lib : Library} {f : Fees} {d : Nat}

/-- The dispatcher returns from every opcode that can add an item. -/
theorem pressed_every (h : PressNeeds j lib f d) {op : UInt8} (some' : adds op ≠ 0) :
    Presses (j.under 112) lib btcdAMD64DispatchOpcodeBase dispatchArgs op := by
  have one {n : Nat} (small : n < 256) (eq : op.toNat = n) : op = UInt8.ofNat n := by
    rw [← eq, UInt8.ofNat_toNat]
  have known := fun I m x => (h.image I m x).dispatches
  have which := (sorted ⟨op.toNat, op.toNat_lt⟩).resolve_left (by rwa [UInt8.ofNat_toNat])
  dsimp only at which
  have call {off n : Nat} {fn : Word} (site : (op.toNat, off, n, fn) ∈ opcodeSites)
      (run : Presses j lib fn opcodeArgs op) := pressed_call known (opcode_site site) run
  have method {off k : Nat} {fn : Word} (site : (op.toNat, k, off, fn) ∈ stackSites)
      (run : Presses j lib fn (stackArgs k) op) := pressed_call known (stack_site site) run
  rcases which with low | eq | mid | eq | eq | eq | eq | eq | eq | eq | eq | eq
  · exact pressed_data (j := j.under 8) h.lower low
  · intro v J s same e
    have name : v.op = 79 := same.trans (one (by decide) eq)
    exact pressed_number (j := j) (i := -1) h (by decide) (by rw [name]; decide +kernel) (by decide)
      (fun s spot c => (negative_go name spot (known _ _ c.extra).code).2) e
  · intro v J s same e
    subst same
    have go {s : State} (c : Crammed j v J s.mem) := small_go mid.1 mid.2 (known _ _ c.extra).code
    exact pressed_number (j := j) (i := (v.op.toNat : Int) - 0x50) h (by omega)
      (go { e.crammed with }).1 (by decide) (fun s spot c => (go c).2 spot) e
  · exact call (off := 1156) (n := 0) (by rw [eq]; decide +kernel) (if_dup_presses h op)
  · intro v J s same e
    have name : v.op = 116 := same.trans (one (by decide) eq)
    have few : v.st.stack.length < 2 ^ 31 := by
      obtain ⟨items, bytes, stack⟩ := e.poised.holds.stack
      have one : items.length ≤ j.pl.rows := stack.2.1
      have := e.crammed.size.2
      change j.pl.rows < _ at this
      rw [bytes, List.length_map]
      omega
    exact pressed_number (j := j) (i := v.st.stack.length) h (by omega)
      (by rw [name]; decide +kernel) (by decide) (fun s spot c =>
        (depth_go name spot (known _ _ c.extra).code).2.2) e
  · rw [one (by decide) eq]
    exact pressed_call known tuck_site (tuck_presses h _)
  · exact call (off := 1454) (n := 0) (by rw [eq]; decide +kernel) (size_presses h op)
  · exact method (off := 1036) (k := 2) (by rw [eq]; decide +kernel)
      (dup_presses h (by decide) (by decide) op)
  · exact method (off := 1060) (k := 3) (by rw [eq]; decide +kernel)
      (dup_presses h (by decide) (by decide) op)
  · exact method (off := 1246) (k := 1) (by rw [eq]; decide +kernel)
      (dup_presses h (by decide) (by decide) op)
  · exact method (off := 1084) (k := 2) (by rw [eq]; decide +kernel)
      (over_presses h (by decide) (by decide) op)
  · exact method (off := 1300) (k := 1) (by rw [eq]; decide +kernel)
      (over_presses h (by decide) (by decide) op)

end BtcLean.Impl.ISA.X86.Loop
