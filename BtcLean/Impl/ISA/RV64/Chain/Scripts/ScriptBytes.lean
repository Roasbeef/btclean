import BtcLean.Impl.ISA.BlockImages.CoreConnectRV64
import BtcLean.Impl.ISA.RV64.Chain.CopyBytes
import BtcLean.Impl.ISA.RV64.Chain.Reached
import BtcLean.Impl.ISA.RV64.WideTactic

/-!
# The copy of the script into the object for a script check

The function copies the script of the spent output byte by byte into the script of the object.

Checked claims:

* `leads_scriptBytes`: the object has the bytes of the script.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {u : Nat → Word} {d src : Word} {n i : Nat}
  {data : List UInt8} {m heap : Memory}

/-- The registers that the whole copy keeps. -/
abbrev objectRest : List Nat :=
  [2, 3, 4, 8, 9, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- The registers that one round keeps. -/
private abbrev objectKept : List Nat :=
  [2, 3, 4, 8, 9, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

set_option maxRecDepth 65536 in
/-- One round of the copy. -/
private theorem objectByte (code : Linked p CoreConnectRV64.image heap)
    (ready : MoveReady 15 10 13 p d src n i u) (off : Apart (d, n) (src, n)) (lt : i < n) :
    Leads p lib ⟨coreRV64CheckInputScriptsBase + 662#64, u, heap⟩
      (MoveRound 15 10 objectKept d src (coreRV64CheckInputScriptsBase + 662#64)
        (coreRV64CheckInputScriptsBase + 678#64) n i u heap) := by
  obtain ⟨from_, to_, u15, u10, u13⟩ := ready
  have code' := code .checkInputScripts
  have gap : Apart (d + BitVec.ofNat 64 i, 1) (src + BitVec.ofNat 64 i, 1) :=
    ((off.mono_right (part_slice (by omega))).symm.mono_right (part_slice (by omega))).symm
  have step (a : Word) : a + (BitVec.ofNat 64 i + 1#64) = a + BitVec.ofNat 64 (i + 1) := by
    rw [BitVec.ofNat_add]
  rv_run code' 662 678
  rw [step, step]
  refine .done ⟨?_, by dsimp only; region, by dsimp only; rv_fact; exact clip_byte _ _,
    by dsimp only; rv_fact, by dsimp only; rv_fact, by dsimp only; rv_keeps⟩
  dsimp only
  by_cases h : d + BitVec.ofNat 64 (i + 1) = d + BitVec.ofNat 64 n
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

set_option maxRecDepth 65536 in
/-- With the source at A5, its end at A4 and the destination at A0, the loop copies the script. -/
theorem leads_scriptBytes (code : Linked p CoreConnectRV64.image m)
    (source : Shown p.readable 1 (src, data.length)) (same : Spells src data m)
    (gap : Apart (d, data.length) (src, data.length))
    (dst : Owned p.readable p.writable 1 (d, data.length)) (wrap : d.toNat + data.length < 2 ^ 64)
    (short : data.length < 2 ^ 63) (u15 : u 15 = src) (u10 : u 10 = d)
    (u14 : u 14 = src + BitVec.ofNat 64 data.length) :
    Leads p lib ⟨coreRV64CheckInputScriptsBase + 652#64, u, m⟩
      (Reached (coreRV64CheckInputScriptsBase + 678#64) fun q out =>
        Changes [(d, data.length)] m out ∧ Spells d data out ∧ Keeps objectRest q u) := by
  have code' := code .checkInputScripts
  have size : u 14 - u 15 + u 10 = d + BitVec.ofNat 64 data.length := by
    rw [u14, u15, u10, BitVec.add_comm src, BitVec.add_sub_cancel, BitVec.add_comm]
  rv_run code' 662 678
  refine leads_branch (fun empty => ?_) fun full => ?_
  · have none : data.length = 0 := by
      have := congrArg (fun x => x - src) empty
      simp only [BitVec.add_comm src, BitVec.add_sub_cancel, BitVec.sub_self] at this
      have := congrArg BitVec.toNat this
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    refine .done ⟨rfl, ?_, ?_, ?_⟩
    · exact fun _ _ => rfl
    · intro i lt
      omega
    · dsimp only; rv_keeps
  · have some : 0 < data.length := by
      refine Nat.pos_of_ne_zero fun none => full ?_
      rw [none]
      exact BitVec.add_zero src
    refine (leads_moveBytes (x := 15) (y := 10) (z := 13) (regs := objectKept) (d := d)
      (src := src) (data := data) (start := m) some (by decide)
      (fun i w heap lt fresh ready => objectByte (code.frozen fresh) ready gap lt) source same gap
      dst wrap (by rv_fact) (by rv_fact)
      (by rv_fact; rw [BitVec.add_comm src, BitVec.add_sub_cancel, BitVec.add_comm])).mono
      fun t ⟨at_, changed, spells, kept⟩ => ?_
    refine ⟨at_, changed, spells, fun k mem => ?_⟩
    have inside : ∀ k ∈ objectRest, k ∈ objectKept := by decide
    rw [kept k (inside k mem)]
    have base : Keeps objectRest
        (Btcd.RiscV.put u 13 (src + BitVec.ofNat 64 data.length - src + d)) u := by rv_keeps
    exact base k mem

end BtcLean.Impl.ISA.RV64.Chain
