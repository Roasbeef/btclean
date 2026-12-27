import BtcLean.Impl.ISA.RV64.LoopNeeds
import BtcLean.Impl.ISA.RV64.LoopWitnessNeeds
import BtcLean.Impl.ISA.RV64.ModelReady

/-!
  # The heap that one opcode takes in the example on RV64

  Checked claims:
  * For every script of at most 10,000 bytes and every transaction in range, one
    opcode takes at most 4 GiB from the heap.
  * All assumptions about the opcodes and the loop hold in the example, for any
    transaction in range, any flags and any two scripts that parse.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.Loop (Job)
open BtcLean.Impl.ISA.Multisig (Call Item)
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.RV64.Runtime (library)
open BtcLean.Script (SpendContext)

variable {scene : Scene} {b : Board} {m : Memory} {script sig : List UInt8}
  {sigs : List (List UInt8)} {body : TxBody} {ctx : SpendContext} {n : Nat}

/-- What one opcode takes from the heap at most, without its VERIFY form. -/
def inner : Nat := 2 ^ 31

/-- What one step takes from the heap at most. -/
def fee : Nat := 2 ^ 32

/-- The allocator rounds up to words. -/
theorem charge_eq (n : Nat) : arena.strict.charge n = 8 * ((n + 7) / 8) := rfl

private theorem removal_small (small : script.length ≤ 10000)
    (short : ∀ s ∈ sigs, s.length ≤ 520) :
    Multisig.removalCost arena.strict script sigs ≤ sigs.length * 20000 := by
  induction sigs generalizing script with
  | nil => exact Nat.zero_le _
  | cons sig rest ih =>
    have less := Script.findAndDelete_length_le script (Script.pushEncoding sig)
    have rest' := ih (less.trans small) fun s mem => short s (.tail _ mem)
    have top := short sig (.head _)
    have push := Script.pushEncoding_length_le top
    rw [Multisig.removalCost, Removal.callCost, List.length_cons, charge_eq, charge_eq]
    omega

private theorem final_length (script : List UInt8) (sigs : List (List UInt8)) :
    (sigs.foldl (fun code sig => Script.findAndDelete code (Script.pushEncoding sig))
      script).length ≤ script.length := by
  induction sigs generalizing script with
  | nil => exact le_rfl
  | cons sig rest ih => exact (ih _).trans (Script.findAndDelete_length_le script _)

private theorem counts {vm : Btcd.RiscV.Word} (same : Spend.TxRead.body m (vm + 8) = body) :
    Spend.TxRead.count m (vm + 8 + 8) = body.inputs.val.length ∧
      Spend.TxRead.count m (vm + 8 + 32) = body.outputs.val.length := by
  subst same
  simp only [Spend.TxRead.body, Spend.TxRead.table_length, and_self]

/-- One signature check takes less than 32 MiB. -/
theorem check_small {a : StackArea} {c : OpCheckSig.Call}
    (same : Spend.TxRead.body m (c.vm + 8) = body) (limits : Spend.TxLimits body)
    (small : script.length ≤ 10000) (short : sig.length ≤ 520) :
    OpCheckSig.checkCost arena.strict scene.hashes signing silent a c script sig m +
      arena.strict.charge 1 ≤ 2 ^ 25 := by
  obtain ⟨ins, outs⟩ := counts same
  have few := limits.inputs
  have some' := limits.outputs
  have push := Script.pushEncoding_length_le short
  have rest := Script.findAndDelete_length_le script (Script.pushEncoding sig)
  simp only [OpCheckSig.checkCost, SigParse.parseCost, BaseVerify.callCost, Removal.callCost,
    Legacy.callCost, Clone.cost, OpCheckSig.Call.verify, ins, outs, charge_eq, Scene.hashes,
    Digest.linked, silent, signing_needs.2]
  omega

/-- One call of OP_CHECKMULTISIG takes at most 512 MiB. -/
theorem multisig_small {c : Call} (same : Spend.TxRead.body m (c.vm + 8) = body)
    (limits : Spend.TxLimits body) (small : script.length ≤ 10000)
    (short : ∀ x ∈ c.sigs, x.bytes.length ≤ 520)
    (few : c.keys.length ≤ 20 ∧ c.sigs.length ≤ c.keys.length) :
    Multisig.multisigCost arena.strict scene.hashes signing 32 c script m ≤ 2 ^ 29 := by
  obtain ⟨ins, outs⟩ := counts same
  have few' := limits.inputs
  have some' := limits.outputs
  have removal := removal_small (sigs := c.sigs.reverse.map Item.bytes) small fun s mem => by
    obtain ⟨x, at_, rfl⟩ := List.mem_map.mp mem
    exact short x (List.mem_reverse.mp at_)
  rw [List.length_map, List.length_reverse] at removal
  have final : (Multisig.finalCode c script).length ≤ script.length := by
    rw [Multisig.finalCode, Script.multisigScriptCode]
    split
    · exact final_length _ _
    · exact le_rfl
  have pass : Multisig.passCost arena.strict scene.hashes signing 32 c
      (Multisig.finalCode c script).length m ≤ 2 ^ 24 := by
    cases kind : c.witness
    · simp only [Multisig.passCost, Multisig.digestCost, kind, Bool.false_eq_true, ite_false,
        Legacy.callCost, Clone.cost, ins, outs, charge_eq, Scene.hashes, Digest.linked,
        signing_needs.2]
      omega
    simp only [Multisig.passCost, Multisig.digestCost, kind, ite_true, SegwitHash.cost,
      SegwitHash.hashing, Segwit.total, charge_eq, signing_needs.2]
    omega
  have passes := Nat.mul_le_mul few.1 pass
  have c1 := charge_eq (24 * c.keys.length)
  have c2 := charge_eq (8 * c.sigs.length)
  have c3 := charge_eq 24
  have c4 := charge_eq 1
  have c5 := charge_eq 32
  unfold Multisig.multisigCost
  rw [c1, c2, c3, c4, c5]
  omega

/-- The heap budget for one opcode of a script that fits in a block. -/
theorem fees_short {grow : Nat} (few : n ≤ 4000000) :
    LoopFees arena.strict n grow 32 inner fee where
  number := by decide
  hash := by decide
  message n le := by
    rw [charge_eq, charge_eq, inner]
    omega
  conditions n k le _ _ top := by
    rw [charge_eq, charge_eq, inner]
    refine le_trans ?_ (Nat.le_add_right ..)
    omega
  verify n le := by
    rw [charge_eq, charge_eq, inner, fee]
    omega

/-- The heap budget for one opcode under the limit for legacy scripts. -/
theorem fees : LoopFees arena.strict 10000 0 32 inner fee := fees_short (by decide)

/-- The premises are the inputs of the example. -/
theorem extra_given (l : b.scene.Fits) (body : ctx.tx.body = b.scene.body)
    (index : ctx.index = b.scene.index) {I : Btcd.RiscV.Word → Prop}
    (h : ∀ x, granted x → I x ∧ m x = b.memory x) :
    LoopGiven permissions b.scene.hashes signing silent ctx b.scene.index
      (b.job ctx fee 0x2000).pl b.pair (bif b.mark then 1 else 0) I m :=
  (loop_given l body index rfl ⟨rfl, rfl⟩).steady h

/-- The signature opcodes have what they need. -/
theorem signature_needs (l : b.scene.Fits) (body : ctx.tx.body = b.scene.body)
    (index : ctx.index = b.scene.index) :
    SignatureNeeds ((b.job ctx fee 0x2000).core.plain inner) (library arena) b.scene.hashes signing
      silent ctx b.scene.index 0x1000 32 where
  checker := rfl
  known _ _ h := (extra_given l body index h).checks
  deep := by
    have one : b.scene.hashes.depth = 0x1000 + 624 := rfl
    have two : signing.depth = 400 := rfl
    have three : ((b.job ctx fee 0x2000).core.plain inner).need = 0x2000 - 176 - 48 := by
      simp only [Job.plain, Job.core, Board.job]
    rw [one, two, three]
    decide
  hash := by change 296 ≤ 0x1000 + 624; decide
  calls := Runtime.calls usable le_rfl signs
  covers := hash_covers
  single I m a c code sig h vm long short := by
    have given := (extra_given l body index h).checks
    have same : Spend.TxRead.body m (c.vm + 8) = b.scene.body := by
      rw [vm]
      exact given.body.symm.trans body
    exact (check_small same l.bounds long short).trans (show 2 ^ 25 ≤ inner by decide)
  operands n k le few := by
    change Multisig.operandCost arena.strict n k ≤ inner
    simp only [Multisig.operandCost, charge_eq, inner]
    omega
  several I m c code h vm long few less short := by
    have given := (extra_given l body index h).checks
    have same : Spend.TxRead.body m (c.vm + 8) = b.scene.body := by
      rw [vm]
      exact given.body.symm.trans body
    exact (multisig_small same l.bounds long short ⟨few, less⟩).trans
      (show 2 ^ 29 ≤ inner by decide)

/-- The example meets all assumptions about the loop. -/
theorem loop_needs (l : b.scene.Fits) (body : ctx.tx.body = b.scene.body)
    (index : ctx.index = b.scene.index)
    (parses : Spend.Parses b.scene.sig ∧ Spend.Parses b.scene.pk) :
    LoopNeeds (b.job ctx fee 0x2000) (library arena) b.scene.hashes signing silent ctx b.scene.index
      b.pair (bif b.mark then 1 else 0) 0x1000 32 inner 0x1000 32 where
  given _ _ h := extra_given l body index h
  calls := loop_library
  signatures := signature_needs l body index
  engine := engine_span
  data := ⟨by decide, fun _ low _ => readable_pos (Nat.lt_of_lt_of_le (by decide) low)⟩
  rules := ⟨rfl, rfl⟩
  fees := fees
  deep := by change 1240 ≤ 0x2000 ∧ 480 + 0x1000 ≤ 0x2000; decide
  list := by change 2 < 2 ^ 61 ∧ (spot 55).toNat % 8 = 0; decide
  sizes i lt := by
    change i < 2 at lt
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact ⟨l.sig, parses.1⟩
    · exact ⟨l.pk, parses.2⟩

end BtcLean.Impl.ISA.RV64.Model
