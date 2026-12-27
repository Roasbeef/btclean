import BtcLean.Impl.ISA.RV64.Chain.CopyBytes
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptKey

/-!
# The bytes of a spent script

`CheckInputScripts` copies each spent script into its own list. The source is in the coin of the
view. The destination is inside the new record, or a new block.

Checked claims:

* `leads_spentBytes`: the loop copies the bytes and keeps the saved registers.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {u : Nat → Word} {d src : Word} {n i : Nat}
  {data : List UInt8} {m heap : Memory}

/-- The registers that the whole copy keeps. -/
abbrev copyRest : List Nat :=
  [2, 3, 4, 8, 9, 11, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- The registers that one round keeps. -/
private abbrev spentKept : List Nat :=
  [2, 3, 4, 8, 9, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

set_option maxRecDepth 65536 in
/-- One round of the copy. -/
private theorem spentByte (code : Linked p CoreConnectRV64.image heap)
    (ready : MoveReady 12 10 14 p d src n i u) (off : Apart (d, n) (src, n)) (lt : i < n) :
    Leads p lib ⟨coreRV64CheckInputScriptsBase + 1940#64, u, heap⟩
      (MoveRound 12 10 spentKept d src (coreRV64CheckInputScriptsBase + 1940#64)
        (coreRV64CheckInputScriptsBase + 1956#64) n i u heap) := by
  obtain ⟨from_, to_, u12, u10, u14⟩ := ready
  have code' := code .checkInputScripts
  have gap : Apart (d + BitVec.ofNat 64 i, 1) (src + BitVec.ofNat 64 i, 1) :=
    ((off.mono_right (part_slice (by omega))).symm.mono_right (part_slice (by omega))).symm
  have step (a : Word) : a + (BitVec.ofNat 64 i + 1#64) = a + BitVec.ofNat 64 (i + 1) := by
    rw [BitVec.ofNat_add]
  rv_run code' 1940 1956
  rw [step, step]
  refine .done ⟨?_, by dsimp only; region, by dsimp only; rv_fact; exact clip_byte _ _,
    by dsimp only; rv_fact, by dsimp only; rv_fact, by dsimp only; rv_keeps⟩
  dsimp only
  by_cases h : d + BitVec.ofNat 64 n = d + BitVec.ofNat 64 (i + 1)
  · rw [ite_eq_left h, ite_eq_left h.symm]
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    rfl

set_option maxRecDepth 65536 in
/-- With the source at A2, its end at A5 and the destination at A0, the loop copies the script. -/
theorem leads_spentBytes (code : Linked p CoreConnectRV64.image m)
    (source : Shown p.readable 1 (src, data.length)) (same : Spells src data m)
    (gap : Apart (d, data.length) (src, data.length))
    (dst : Owned p.readable p.writable 1 (d, data.length)) (wrap : d.toNat + data.length < 2 ^ 64)
    (short : data.length < 2 ^ 63) (u12 : u 12 = src) (u10 : u 10 = d)
    (u15 : u 15 = src + BitVec.ofNat 64 data.length) :
    Leads p lib ⟨coreRV64CheckInputScriptsBase + 1930#64, u, m⟩
      (Reached (coreRV64CheckInputScriptsBase + 1956#64) fun q out =>
        Changes [(d, data.length)] m out ∧ Spells d data out ∧ Keeps copyRest q u) := by
  have code' := code .checkInputScripts
  have size : u 15 - u 12 + u 10 = d + BitVec.ofNat 64 data.length := by
    rw [u15, u12, u10, BitVec.add_comm src, BitVec.add_sub_cancel, BitVec.add_comm]
  rv_run code' 1940 1956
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
    refine (leads_moveBytes (x := 12) (y := 10) (z := 14) (regs := spentKept) (d := d)
      (src := src) (data := data) (start := m) some (by decide)
      (fun i w heap lt fresh ready => spentByte (code.frozen fresh) ready gap lt) source same gap
      dst wrap (by rv_fact) (by rv_fact)
      (by rv_fact; rw [BitVec.add_comm src, BitVec.add_sub_cancel, BitVec.add_comm])).mono
      fun t ⟨at_, changed, spells, kept⟩ => ?_
    refine ⟨at_, changed, spells, fun k mem => ?_⟩
    have inside : ∀ k ∈ copyRest, k ∈ spentKept := by decide
    rw [kept k (inside k mem)]
    have base : Keeps copyRest
        (Btcd.RiscV.put u 14 (src + BitVec.ofNat 64 data.length - src + d)) u := by rv_keeps
    exact base k mem

end BtcLean.Impl.ISA.RV64.Chain
