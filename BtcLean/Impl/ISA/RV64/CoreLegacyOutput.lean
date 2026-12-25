import BtcLean.Impl.ISA.Core.VectorCount
import BtcLean.Impl.ISA.RV64.CoreCounts
import BtcLean.Impl.ISA.RV64.CoreLegacyInput
import BtcLean.Impl.ISA.X86.StackReads

/-!
  # One output in RV64 legacy signature hashing

  The number of outputs depends on the hash type. Under SINGLE the loop
  writes blank outputs before the signed position.

  Checked claims:
  * The count is zero for NONE, the index plus one for SINGLE and the size
    of the vector for the other modes.
  * Each pass gives the serializer the right record or the local blank one.
-/

namespace BtcLean.Impl.ISA.RV64.CoreLegacy

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (isNone isSingle)
open CoreSha (Service saved)
open Eval.WitnessHash
open CoreSpend (Room)
open X86 (Counts.value Counts.signed Counts.add Counts.same)

set_option maxRecDepth 65536

variable {p : Permissions} {sp tx gp tp row : Word} {m : Memory}
  {r a b : Nat → Word} {i j n : Nat} {method : UInt8}

/-- NONE has the base type two. -/
theorem none_test (method : UInt8) :
    (fullWord method &&& 31#64 == 2#64) = isNone method.toUInt32 := by
  have all : ∀ i : Fin 256, (fullWord ⟨⟨i⟩⟩ &&& 31#64 == 2#64) =
      isNone (⟨⟨i⟩⟩ : UInt8).toUInt32 := by decide +kernel
  exact all method.toBitVec.toFin

/-- SINGLE has the base type three. -/
theorem single_test (method : UInt8) :
    (fullWord method &&& 31#64 == 3#64) = isSingle method.toUInt32 := by
  have all : ∀ i : Fin 256, (fullWord ⟨⟨i⟩⟩ &&& 31#64 == 3#64) =
      isSingle (⟨⟨i⟩⟩ : UInt8).toUInt32 := by decide +kernel
  exact all method.toBitVec.toFin

/-- The registers that are live after the inputs. -/
structure Rest (sp tx gp tp : Word) (i : Nat) (g : Nat → Word) : Prop where
  /-- The stack pointer. -/
  top : g 2 = sp
  /-- The global pointer. -/
  gp : g 3 = gp
  /-- The thread pointer. -/
  tp : g 4 = tp
  /-- The hash context. -/
  hash : g 20 = sp + mainAt
  /-- The transaction. -/
  tx : g 21 = tx
  /-- The signed position. -/
  signed : g 27 = word i

/-- These registers are callee-saved. -/
theorem Rest.same (h : Rest sp tx gp tp i a) (same : ∀ q ∈ [2, 3, 4, 20, 21, 27], b q = a q) :
    Rest sp tx gp tp i b :=
  ⟨(same 2 (by simp)).trans h.top, (same 3 (by simp)).trans h.gp, (same 4 (by simp)).trans h.tp,
    (same 20 (by simp)).trans h.hash, (same 21 (by simp)).trans h.tx,
    (same 27 (by simp)).trans h.signed⟩

/-- The live registers in the output loop. -/
structure Rows (sp tx gp tp : Word) (i j n : Nat) (g : Nat → Word) : Prop
    extends Rest sp tx gp tp i g where
  /-- The position. -/
  index : g 8 = word j
  /-- The distance of the record. -/
  dist : g 9 = word (40 * j)
  /-- The number of outputs that are written. -/
  count : g 18 = word n
  /-- The base type of SINGLE. -/
  three : g 19 = 3
  /-- The script object of the local blank output. -/
  blank : g 22 = sp + 512#64
  /-- The inline capacity. -/
  limit : g 23 = 28
  /-- The amount of a blank output. -/
  amount : g 24 = -1

/-- NONE writes the count zero. -/
theorem countNone (env : Env p sp m) (live : Rest sp tx gp tp i r) (loc : Locals m sp i n method)
    (none : isNone method.toUInt32 = true) :
    CheckedArrives p ⟨here + 690, r, m⟩ (fun t => Call .count sp t.regs m (sp + mainAt) 710#64 t ∧
      Rest sp tx gp tp i t.regs ∧ t.regs 11 = 0) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have top := live.top
  have r20 := live.hash
  have test := eq_of_beq ((none_test method).trans none)
  rv_steps 2 linked ex room [top, r20, loc.kind, test]
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, top, rfl, rfl, fun _ _ => rfl⟩,
    live.same (by simp [put_apply]), rfl⟩

/-- SINGLE writes the outputs up to the signed position. -/
theorem countSingle (env : Env p sp m) (live : Rest sp tx gp tp i r)
    (loc : Locals m sp i n method) (single : isSingle method.toUInt32 = true)
    (small : i < 2 ^ 30) :
    CheckedArrives p ⟨here + 690, r, m⟩ (fun t => Call .count sp t.regs m (sp + mainAt) 1126#64 t ∧
      Rest sp tx gp tp i t.regs ∧ t.regs 11 = word (i + 1) ∧ t.regs 18 = word (i + 1)) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have top := live.top
  have r20 := live.hash
  have r27 := live.signed
  have test := eq_of_beq ((single_test method).trans single)
  have step : word i + 1#64 = word (i + 1) := Counts.add i 1
  have sign := Counts.signed (n := i + 1) (by omega)
  have wide := CoreSpend.shifts (n := i + 1) (by omega)
  rv_steps 4 linked ex room [top, r20, r27, loc.kind, test, (by decide : (3#64 != 2#64) = true),
    (by decide : (3#64 == 3#64) = true), step, sign, wide] 1110
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, top, rfl, rfl, fun _ _ => rfl⟩,
    live.same (by simp [put_apply]), rfl, rfl⟩

/-- The narrow product with the inverse is the count. -/
theorem narrow_count {x y : Word} (gap : y.toNat = x.toNat + 40 * n) (small : n ≤ 2 ^ 17) :
    BitVec.signExtend 64 (BitVec.truncate 32
      ((y + -x).sshiftRight 3 * 14757395258967641293#64)) = word n := by
  have := Core.VectorCount.outputs gap small
  rw [BitVec.sub_eq_add_neg] at this
  exact (congrArg (fun w : Word => (w.truncate 32).signExtend 64) this).trans
    (Counts.signed (by omega))

/-- The other modes write all outputs. -/
theorem countAll (env : Env p sp m) (live : Rest sp tx gp tp i r)
    (loc : Locals m sp i q method) (none : isNone method.toUInt32 = false)
    (single : isSingle method.toUInt32 = false)
    (first : DataAccess p.readable (tx + 24#64) 8) (last : DataAccess p.readable (tx + 32#64) 8)
    (gap : (readLE m (tx + 32#64) 8).toNat = (readLE m (tx + 24#64) 8).toNat + 40 * n)
    (count : n ≤ 2 ^ 17) (cell : DataAccess p.readable coreRV64InverseFiveBase 8)
    (inverse : readLE m coreRV64InverseFiveBase 8 = 14757395258967641293) :
    CheckedArrives p ⟨here + 690, r, m⟩ (fun t => Call .count sp t.regs m (sp + mainAt) 1126#64 t ∧
      Rest sp tx gp tp i t.regs ∧ t.regs 11 = word n ∧ t.regs 18 = word n) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have top := live.top
  have r20 := live.hash
  have r21 := live.tx
  have test : (fullWord method &&& 31#64 != 2#64) = true := by
    rw [bne, none_test method, none]
    rfl
  have test' := (single_test method).trans single
  have wide := CoreSpend.shifts (n := n) (by omega)
  have narrow := narrow_count gap count
  change DataAccess p.readable (here + 2765510#64) 8 at cell
  change readLE m (here + 2765510#64) 8 = _ at inverse
  rv_steps 4 linked ex room [top, r20, r21, loc.kind, test, test', inverse, narrow, wide] 1110
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, top, rfl, rfl, fun _ _ => rfl⟩,
    live.same (by simp [put_apply]), rfl, rfl⟩

/-- An empty vector ends the outputs. -/
theorem rowsNone (env : Env p sp m) (zero : r 18 = 0) :
    CheckedArrives p ⟨here + 1126, r, m⟩ (fun t => t.pc = here + 710 ∧ t.mem = m ∧
      t.regs = r) := by
  have linked := env.text.1
  have ex := env.text.2
  rv_steps 1 linked ex linked [zero] 710
  exact ⟨_, .refl, rfl, rfl, rfl⟩

/-- The loop starts at the first output. -/
theorem rowsStart (env : Env p sp m) (live : Rest sp tx gp tp i r) (count : r 18 = word n)
    (some : 0 < n) (small : n < 2 ^ 30) :
    CheckedArrives p ⟨here + 1126, r, m⟩ (fun t => t.pc = here + 1172 ∧ t.mem = m ∧
      Rows sp tx gp tp i 0 n t.regs) := by
  have linked := env.text.1
  have ex := env.text.2
  have top := live.top
  have test : (word n == 0#64) = false :=
    (Counts.same (n := n) (k := 0) (by omega) (by omega)).trans (decide_eq_false (by omega))
  rv_steps 2 linked ex linked [top, count, test] 1172
  exact ⟨_, .refl, rfl, rfl, ⟨live.same (by simp [put_apply]), rfl, rfl, count, rfl, rfl, rfl,
    rfl⟩⟩

end BtcLean.Impl.ISA.RV64.CoreLegacy
