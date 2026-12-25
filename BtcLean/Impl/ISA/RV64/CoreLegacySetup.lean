import BtcLean.Impl.ISA.Core.VectorCount
import BtcLean.Impl.ISA.RV64.CoreLegacyOutput

/-!
  # The setup of the RV64 legacy signature hash

  The context is cleared and constructed. The version and the input count
  are written. Then the fixed locals of the loops are stored.

  Checked claims:
  * The count is one under ANYONECANPAY and the size of the input vector
    otherwise.
  * The first pass of the input loop starts with every local in its slot.
-/

namespace BtcLean.Impl.ISA.RV64.CoreLegacy

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (anyoneCanPay)
open CoreSha (Service saved)
open Eval.WitnessHash

set_option maxRecDepth 65536

variable {p : Permissions} {sp tx script gp tp : Word} {m : Memory} {r a b : Nat → Word} {i n : Nat}
  {method : UInt8}

/-- The live registers of the setup. -/
structure Begun (sp tx script gp tp : Word) (i : Nat) (g : Nat → Word) : Prop where
  /-- The stack pointer. -/
  top : g 2 = sp
  /-- The global pointer. -/
  gp : g 3 = gp
  /-- The thread pointer. -/
  tp : g 4 = tp
  /-- The script object. -/
  script : g 8 = script
  /-- The signed position. -/
  index : g 9 = word i
  /-- The hash context. -/
  hash : g 20 = sp + mainAt
  /-- The transaction. -/
  tx : g 21 = tx
  /-- The signed position as passed. -/
  signed : g 27 = word i

/-- These registers are callee-saved. -/
theorem Begun.same (h : Begun sp tx script gp tp i a)
    (same : ∀ q ∈ [2, 3, 4, 8, 9, 20, 21, 27], b q = a q) : Begun sp tx script gp tp i b :=
  ⟨(same 2 (by simp)).trans h.top, (same 3 (by simp)).trans h.gp, (same 4 (by simp)).trans h.tp,
    (same 8 (by simp)).trans h.script, (same 9 (by simp)).trans h.index,
    (same 20 (by simp)).trans h.hash, (same 21 (by simp)).trans h.tx,
    (same 27 (by simp)).trans h.signed⟩

/-- The cleared hash context. -/
def wiped (m : Memory) (sp : Word) : Memory :=
  let m := storeLE 8 m (sp + 608#64) 0#64
  let m := storeLE 8 m (sp + 616#64) 0#64
  let m := storeLE 8 m (sp + 624#64) 0#64
  let m := storeLE 8 m (sp + 632#64) 0#64
  let m := storeLE 8 m (sp + 640#64) 0#64
  let m := storeLE 8 m (sp + 648#64) 0#64
  let m := storeLE 8 m (sp + 656#64) 0#64
  let m := storeLE 8 m (sp + 664#64) 0#64
  let m := storeLE 8 m (sp + 672#64) 0#64
  let m := storeLE 8 m (sp + 680#64) 0#64
  let m := storeLE 8 m (sp + 688#64) 0#64
  let m := storeLE 8 m (sp + 696#64) 0#64
  storeLE 8 m (sp + 704#64) 0#64

/-- Only the context is cleared. -/
theorem wiped_changes (m : Memory) (sp : Word) :
    Changes (spots sp [(mainAt, 104)]) m (wiped m sp) := by
  unfold wiped
  rv_spots

/-- The context is cleared and constructed. -/
theorem clearSite (env : Env p sp m) (top : r 2 = sp) (script_ : r 8 = script)
    (index : r 9 = word i) (tx_ : r 21 = tx) (signed_ : r 27 = word i) :
    CheckedArrives p ⟨here + 166, r, m⟩ (fun t =>
      Call .construct sp t.regs (wiped m sp) (sp + mainAt) 228#64 t ∧
      Begun sp tx script (r 3) (r 4) i t.regs ∧ t.regs 18 = r 18) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  rv_steps 14 linked ex room [top]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, rfl, fun _ _ => rfl⟩,
    ⟨top, rfl, rfl, script_, index, rfl, tx_, signed_⟩, rfl⟩

/-- The ANYONECANPAY bit is stored and the version is written. -/
theorem versionSite (env : Env p sp m) (live : Begun sp tx script gp tp i r)
    (full : readLE m (sp + 48#64) 8 = fullWord method)
    (read : DataAccess p.readable (tx + 48#64) 4) :
    CheckedArrives p ⟨here + 228, r, m⟩ (fun t =>
      Call .write sp t.regs (storeLE 4 (storeLE 8 m (sp + 16#64) (fullWord method &&& 128#64))
        (sp + 140#64) (signed (readLE m (tx + 48#64) 4))) (sp + mainAt) 254#64 t ∧
      Begun sp tx script gp tp i t.regs ∧ t.regs 18 = r 18 ∧
      t.regs 19 = fullWord method &&& 128#64 ∧ t.regs 11 = sp + 140#64 ∧ t.regs 12 = 4#64) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have top := live.top
  have r20 := live.hash
  have r21 := live.tx
  rv_steps 3 linked ex room [top, r20, r21, full]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, rfl, fun _ _ => rfl⟩, live.same (by simp [put_apply]),
    rfl, rfl, rfl, rfl⟩

/-- With ANYONECANPAY the count is one. -/
theorem payAlone (env : Env p sp m) (live : Begun sp tx script gp tp i r)
    (pay : r 19 = fullWord method &&& 128#64) (one : anyoneCanPay method.toUInt32 = true) :
    CheckedArrives p ⟨here + 254, r, m⟩ (fun t =>
      Call .count sp t.regs m (sp + mainAt) 270#64 t ∧ Begun sp tx script gp tp i t.regs ∧
      t.regs 11 = 1#64) := by
  have linked := env.text.1
  have ex := env.text.2
  have top := live.top
  have r20 := live.hash
  have test : (fullWord method &&& 128#64 == 0#64) = false := (pay_test method).trans (by simp
    [one])
  rv_steps 2 linked ex linked [r20, pay, test]
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, top, rfl, rfl, fun _ _ => rfl⟩,
    live.same (by simp [put_apply]), rfl⟩

/-- Otherwise all inputs are counted. -/
theorem payAll (env : Env p sp m) (live : Begun sp tx script gp tp i r)
    (pay : r 19 = fullWord method &&& 128#64) (all : anyoneCanPay method.toUInt32 = false)
    (factor : r 18 = 5675921253449092805)
    (first : DataAccess p.readable tx 8) (last : DataAccess p.readable (tx + 8#64) 8)
    (gap : (readLE m (tx + 8#64) 8).toNat = (readLE m tx 8).toNat + 104 * n) (few : n ≤ 2 ^ 15) :
    CheckedArrives p ⟨here + 254, r, m⟩ (fun t =>
      Call .count sp t.regs (storeLE 8 m (sp + 24#64) (word n)) (sp + mainAt) 1272#64 t ∧
      Begun sp tx script gp tp i t.regs ∧ t.regs 11 = word n ∧ t.regs 18 = word n) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have top := live.top
  have r20 := live.hash
  have r21 := live.tx
  have test : (fullWord method &&& 128#64 == 0#64) = true := (pay_test method).trans (by simp [all])
  have total : (readLE m (tx + 8#64) 8 + -readLE m tx 8).sshiftRight 3 *
      5675921253449092805#64 = word n := by
    rw [← BitVec.sub_eq_add_neg]
    exact Core.VectorCount.inputs gap few
  have sign := X86.Counts.signed (n := n) (by omega)
  have wide := CoreSpend.shifts (n := n) (by omega)
  rv_steps 3 linked ex room [top, r20, r21, pay, test, factor, total, sign, wide]
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, top, rfl, rfl, fun _ _ => rfl⟩,
    live.same (by simp [put_apply]), rfl, rfl⟩

/-- The count one is stored. -/
theorem aloneReady (env : Env p sp m) (live : Begun sp tx script gp tp i r) :
    CheckedArrives p ⟨here + 270, r, m⟩ (fun t => t.pc = here + 274 ∧
      t.mem = storeLE 8 m (sp + 24#64) 1#64 ∧ Begun sp tx script gp tp i t.regs) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have top := live.top
  rv_steps 1 linked ex room [top] 274
  exact ⟨_, .refl, rfl, rfl, live.same (by simp [put_apply])⟩

/-- The loop is entered because the index names an input. -/
theorem allReady (env : Env p sp m) (live : Begun sp tx script gp tp i r) (count : r 18 = word n)
    (some : 0 < n) (few : n ≤ 2 ^ 15) :
    CheckedArrives p ⟨here + 1272, r, m⟩ (fun t => t.pc = here + 274 ∧ t.mem = m ∧
      Begun sp tx script gp tp i t.regs) := by
  have linked := env.text.1
  have ex := env.text.2
  have test : (word n != 0#64) = true := by
    rw [bne, show (word n == 0#64) = false from
      (X86.Counts.same (n := n) (k := 0) (by omega) (by omega)).trans
        (decide_eq_false (by omega))]
    rfl
  rv_steps 1 linked ex linked [count, test] 274
  exact ⟨_, .refl, rfl, rfl, live⟩

/-- The fixed locals of the loops. -/
def started (m : Memory) (sp : Word) (i : Nat) (method : UInt8) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 72#64) (word (104 * i))) (sp + 32#64)
    (sp + 152#64)) (sp + 64#64) (sp + 144#64)) (sp + 40#64) (modeWord method)

/-- The loop registers and the fixed locals are set. -/
theorem loopSite (env : Env p sp m) (live : Begun sp tx script gp tp i r)
    (kind : readLE m (sp + 8#64) 8 = fullWord method &&& 31#64) :
    CheckedArrives p ⟨here + 274, r, m⟩ (fun t => t.pc = here + 312 ∧
      t.mem = started m sp i method ∧ Live sp script tx gp tp i 0 t.regs) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have top := live.top
  have r9 := live.index
  have r8 := live.script
  have times : word i * 104#64 = word (104 * i) := by
    simp only [word, ← BitVec.ofNat_mul, Nat.mul_comm]
  have mode : BitVec.signExtend 64 (BitVec.truncate 32
      ((fullWord method &&& 31#64) + 18446744073709551614#64)) = modeWord method := rfl
  have slot : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 72#64) (word (104 * i)))
      (sp + 32#64) (sp + 152#64)) (sp + 64#64) (sp + 144#64)) (sp + 8#64) 8 =
      fullWord method &&& 31#64 := by
    rw [X86.StackReads.skip _ _ (by decide), X86.StackReads.skip _ _ (by decide),
      X86.StackReads.skip _ _ (by decide), kind]
  rv_steps 4 linked ex room [top, r9, times, kind, slot, mode] 312
  exact ⟨_, .refl, rfl, rfl, ⟨top, live.gp, live.tp, r8, rfl, rfl, rfl, live.hash, live.tx, rfl,
    rfl, live.signed⟩⟩

end BtcLean.Impl.ISA.RV64.CoreLegacy
