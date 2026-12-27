import BtcLean.Impl.ISA.RV64.Parse.HashCompact
import BtcLean.Impl.ISA.X86.Chain.Hasher
import BtcLean.Impl.ISA.X86.Parse.HashSink

/-!
  # The hash of a length in Core on x86-64

  Checked claims:
  * `leads_writeCompact`: `WriteCompactSize` appends the CompactSize encoding to
    the message of the hasher.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (buffered_across)
open BtcLean.Impl.ISA.RV64.Parse (spells_byte spells_word compact_one compact_two compact_four)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Core.Sha (Buffered)
open Chain Wide

variable {p : Permissions} {lib : Library} {fs v h : Word} {m : Memory} {r : Nat → Word}
  {f : Flags} {bytes : List UInt8} {n : Nat}

/-- The places of a call of the hasher. -/
local macro "site" : tactic => `(tactic| (constructor <;> x_side))

/-- A change apart from the hasher. -/
local macro "away" : tactic => `(tactic| (simp only [↓readPut]; region))

set_option maxRecDepth 65536 in
/-- `WriteCompactSize` for the hasher. The number is below 2 ^ 32. -/
theorem leads_writeCompact (env : HashEnv p lib fs v m) (sink : HashSink p r (r 7) h 4168 m)
    (prior : Buffered m h bytes) (size : r 6 = BitVec.ofNat 64 n) (small : n < 2 ^ 32)
    (fits : bytes.length + 5 < 2 ^ 64) :
    Leads p lib ⟨coreAMD64WriteCompactBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64WriteCompactBase, r, f, m, fs⟩
        [(r 4 - 4168#64, 4168), (h, 104)] fun _ heap =>
          Buffered heap h (bytes ++ CompactSize.encode (UInt64.ofNat n))) := by
  have ⟨host, known, ⟨cover, hasher, lengths⟩, _⟩ := env
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨link, df, stack, stream, target, object, one, two, three⟩ := sink
  have stack : Owned (reads p) (writes p) 16 (r 4 - 4168#64, 4176) := stack
  have one : Apart (r 4 - 4168#64, 4176) (r 7 + 8#64, 8) := one
  have two : Apart (r 4 - 4168#64, 4176) (h, 104) := two
  have code' := lengths .writeCompact
  x_run code'
  rw [toNat_small (by omega)]
  refine leads_branch (fun one => ?_) fun many => ?_
  · x_run code'
    x_call leads_hasherWrite cover hasher (site := by site) (al := 1)
      (prior := buffered_across prior (rs := [(r 4 - 64#64, 64)]) (by region) (by away))
      (text := spells_byte (x := UInt8.ofNat n)
        (by x_fact; apply BitVec.eq_of_toNat_eq; simp)) (n := 1) (length := rfl)
      (small := by omega) with q heap changes ⟨next, _⟩
    have code' := lengths .writeCompact
    x_run code'
    x_run code'
    x_return
    rw [compact_one (by omega)]
    exact next
  x_run code'
  rw [toNat_small (by omega)]
  refine leads_branch (fun two => ?_) fun big => ?_
  · x_run code'
    x_call leads_hasherWrite cover hasher (site := by site) (al := 1)
      (prior := buffered_across prior (rs := [(r 4 - 64#64, 64)]) (by region) (by away))
      (text := spells_byte (x := 0xFD) (by x_fact; rfl)) (n := 1) (length := rfl)
      (small := by omega) with q heap changes ⟨next, _⟩
    have code' := lengths .writeCompact
    x_run code'
    x_call leads_hasherWrite cover hasher (site := by site) (al := 1)
      (prior := buffered_across next (rs := [(r 4 - 64#64, 64)]) (by region) (by away))
      (text := spells_word (k := 2) (v := BitVec.ofNat 16 n) (by decide)
        (by x_fact; apply BitVec.eq_of_toNat_eq; simp)) (n := 2)
      (length := encodeBitVecLE_length 2 _) (small := by simp; omega)
      with q2 heap2 changes2 ⟨next, _⟩
    have code' := lengths .writeCompact
    x_run code'
    x_run code'
    x_return
    rw [compact_two (by omega) (by omega)]
    simpa using next
  · x_run code'
    have high : BitVec.ofNat 64 n >>> 32 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, toNat_small (by omega), Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt small]
      rfl
    refine leads_branch (fun no => absurd no (by rw [high]; decide)) fun _ => ?_
    x_run code'
    x_call leads_hasherWrite cover hasher (site := by site) (al := 1)
      (prior := buffered_across prior (rs := [(r 4 - 64#64, 64)]) (by region) (by away))
      (text := spells_byte (x := 0xFE) (by x_fact; rfl)) (n := 1) (length := rfl)
      (small := by omega) with q heap changes ⟨next, _⟩
    have code' := lengths .writeCompact
    x_run code'
    x_call leads_hasherWrite cover hasher (site := by site) (al := 1)
      (prior := buffered_across next (rs := [(r 4 - 64#64, 64)]) (by region) (by away))
      (text := spells_word (k := 4) (v := BitVec.ofNat 32 n) (by decide)
        (by x_fact; apply BitVec.eq_of_toNat_eq; simp)) (n := 4)
      (length := encodeBitVecLE_length 4 _) (small := by simp; omega)
      with q2 heap2 changes2 ⟨next, _⟩
    have code' := lengths .writeCompact
    x_run code'
    x_run code'
    x_return
    rw [compact_four (by omega) small]
    simpa using next

end BtcLean.Impl.ISA.X86.Parse
