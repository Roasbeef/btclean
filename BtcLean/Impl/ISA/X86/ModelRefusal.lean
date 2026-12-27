import BtcLean.Impl.ISA.X86.EngineRefusesSpends
import BtcLean.Impl.ISA.X86.ModelEngineSpends
import BtcLean.Impl.ISA.X86.ModelPush

/-!
  # The example runtime when btcd refuses a spend by its witness on x86-64

  Checked claims:
  * The runtime copies the error of buildWitnessProgram, with or without the calls for the
    push of a nested program before it.
  * For each spend with an empty witness that fits in the example and that the witness
    rule refuses before any script runs, NewEngine returns btcd's error, and the Script rule
    refuses the spend.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.BuildWitness (Refusal)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Script
open BtcLean.Serialize

variable {i k : Nat} {input : TxIn} {sig pk : List UInt8} {flags : Script.Flags} {f : Flags}
  {r : Nat → Word} {m : Memory} {coins : List Coin} {tx : Tx} {coin : Coin} {s t : State}
  {P Q alive : Word → Prop} {why : Refusal}

/-- A runtime that keeps more bytes meets the contract as well. -/
private theorem fewer (h : Runtime permissions respond Q s) (sub : ∀ x, P x → Q x) :
    Runtime permissions respond P s := fun u run at_ image ty arg link lo hi => by
  obtain ⟨v, reply, ⟨pc, top, bp, g, seg, low, high, keep⟩, ⟨⟨nonzero, read, free⟩, rest⟩⟩ :=
    h u run at_ image ty arg link lo hi
  exact ⟨v, reply, ⟨pc, top, bp, g, seg, low, high, fun x mine => keep x (sub x mine)⟩,
    ⟨nonzero, read, free.mono fun _ no mine => no (sub _ mine)⟩, rest⟩

/-- The runtime copies the error of the witness helper. -/
theorem refusal_runtime (used : arena.used m = 0)
    (idle : ∀ x, alive x → Busy 0 x := by exact fun _ => busy_live) :
    RefusalRuntime permissions alive respond old tls r f m := fun vm pair main alt s u via
    rest => by
  obtain ⟨-, count, -⟩ := stacks_place used via idle
  have after : 6070 ≤ arena.used u.mem ∧ arena.used u.mem ≤ 6081 := by
    rcases rest with rfl | ⟨b, g, fs, src, n, few, push⟩
    · omega
    · exact (push_place push count (by decide) few).1
  refine fewer (box_runtime (by omega)) fun x mine => ?_
  rcases mine with mine | ⟨j, lt, rfl⟩
  · have := busy_objects idle x (.inl (.inl mine))
    exact ⟨by have := this.1; omega, this.2⟩
  · have place : 0x4000000 + 8 * 0xf1fff800000 + 0x1000 ≤
        (BuildWitness.frame old + 88 + BitVec.ofNat 64 j).toNat := by
      interval_cases j <;> decide
    refine ⟨.inr place, fun mine => ?_⟩
    have := records mine
    omega

/-- For every spend with an empty witness that fits in the example, NewEngine returns the
error of btcd if the witness rule refuses the spend before any script runs. The Script rule
refuses it, too. -/
theorem engine_refusal_example (bounds : Spend.TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (size : sig.length ≤ 10000 ∧ pk.length ≤ 10000)
    (parsed : Spend.Parses sig ∧ Spend.Parses pk) (active : flags.witness = true)
    (both : flags.p2sh = true) (empty : tx.inputWitness i = [])
    (push : isPayToScriptHash pk = true → isPushOnly sig = true)
    (reason : refusal sig pk (tx.inputWitness i) = some why) :
    Refuses why permissions live respond old tls (registers flags i pk) f
      (start tx.body i input sig pk) (scriptCheck flags coins i tx) := by
  have l := fits_of bounds selected left size.1 size.2
  have h := engine_caller (ctx := ⟨coins.map Coin.output, i, tx⟩) (f := f) (flags := flags)
    (depth := 2704 + reach) (n := 0) l rfl parsed.1 parsed.2 (fun _ => both) (fun _ => empty)
    (by decide) (by decide)
  have image {base : Word} {text : Array (BitVec 8)} (mem : (base, text) ∈ code) :
      Loaded live old (start tx.body i input sig pk) base text
        (UserSpan permissions.executable base text.size) := coded l mem
  have const {base : Word} {text : Array (BitVec 8)} (mem : (base, text) ∈ data) :
      Loaded live old (start tx.body i input sig pk) base text
        (UserSpan permissions.readable base text.size) := described l mem
  have nonempty : sig ≠ [] ∨ pk ≠ [] := by
    by_contra none
    obtain ⟨rfl, rfl⟩ := not_or.mp none |>.imp not_not.mp not_not.mp
    rw [empty] at reason
    exact absurd reason (by simp [refusal, witnessProgram?, isPayToScriptHash])
  refine h.refuses_witness reason active nonempty (fun lock => ⟨push lock, redeem_stack l⟩)
    ⟨image (by simp [code, engine]), image (by simp [code, engine]),
      image (by simp [code, OpCheckSig.texts]), const (by simp [data, constants])⟩
    (refusal_runtime (start_used l)) (fun wrapped => ?_) ordered selected spent left right
  subst wrapped
  have found : (witnessProgram? (FinalData.last sig).data).isSome := by
    unfold refusal at reason
    by_cases native : (witnessProgram? pk).isSome
    · rw [ite_eq_left native] at reason
      split at reason <;> cases reason
    rw [ite_eq_right native] at reason
    by_contra none
    rw [ite_eq_right fun both' => none both'.2] at reason
    split at reason <;> cases reason
  obtain ⟨⟨ver, program⟩, found⟩ := Option.isSome_iff_exists.mp found
  have few := (Program.size found).2
  exact ⟨⟨image (by simp [code, engine]), const (by simp [data, OpCheckSig.tables, GoType.base,
      GoType.image]), image (by simp [code, hashing]), const (by simp [data, OpCheckSig.tables,
      GoElement.base, GoElement.image]), image (by simp [code, OpCheckSig.texts]),
      image (by simp [code, OpCheckSig.texts]), image (by simp [code, OpCheckSig.texts])⟩,
    fun _ _ _ => push_runtime (start_used l) (by omega)⟩

end BtcLean.Impl.ISA.X86.Model
