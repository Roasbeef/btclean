import BtcLean.Impl.ISA.X86.LoopSpendJob
import BtcLean.Impl.ISA.X86.ModelDawn

/-!
  # The example memory at the entry of btcd's script loop on x86-64

  The theorems about the loop assume many facts about one memory. The memory of
  the example holds a transaction, two scripts and an engine for them, as the
  caller of Execute sees them.

  Checked claims:
  * This memory has every fact about the stack, the engine, the transaction and
    the scripts that the loop needs, with and without the P2SH mark.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Spend (flagWord)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Script (SignatureChecker SpendContext)

variable {body : TxBody} {i n depth spare fee need : Nat} {input : TxIn} {sig pk : List UInt8}
  {flags : Script.Flags} {a x : Word} {m : Memory} {mark : Bool} {f : Flags} {H : GoHeap}
  {ctx : SpendContext}

/-- The objects of the loop at the start of the input script. -/
def scenery (size : Nat) : Place := sceneAt 0 0xc000 size

/-- The two scripts. -/
def pair (sig pk : List UInt8) : Scripts := fun i =>
  if i = 0 then (sig, 0xc000, sig.length) else (pk, 0x9000, pk.length)

/-- A part of an engine word that does not depend on the example. -/
private theorem fixed_part (v : Word) (o w : Nat) (r : Word)
    (at_ : engineWord mark (start body i input sig pk) flags i sig.length pk.length (o / 8) = v)
    (value : v >>> (8 * (o % 8)) &&& BitVec.ofNat 64 (2 ^ (8 * w) - 1) = r)
    (few : o + w ≤ 488) (one : o % 8 + w ≤ 8) :
    readLE (board mark body i input sig pk flags) (spot 0 + word o) w = r :=
  ground_read at_ value few one

/-- The scripts of the example are in the list of the engine. -/
theorem listed (l : Fits body i input sig pk) (k : Nat) (lt : k < 2) :
    ScriptAt permissions granted (board mark body i input sig pk flags) (spot 55) k
      (pair sig pk k).2.1 (pair sig pk k).2.2 (pair sig pk k).1 := by
  have one := l.sigSmall
  have two := l.pkSmall
  have text {a : Word} {bytes : List UInt8}
      (low : 0x1000 ≤ a.toNat ∧ a.toNat + bytes.length ≤ 0xf000)
      (contents : ∀ j (hj : j < bytes.length), Spend.TxFixture.memory body i input sig pk segments
        (a + word j) = bytes[j].toBitVec) :
      Span (Multisig.Seen permissions granted) a bytes.length ∧
        ∀ j (hj : j < bytes.length),
          board mark body i input sig pk flags (a + word j) = bytes[j].toBitVec := by
    have held : Low a bytes.length := .inl (by omega)
    refine ⟨held.held.mono fun _ h => ⟨h.1, .inl (issued_lasting h.2)⟩, fun j lt => ?_⟩
    refine (board_same (held.held.2 j lt).2).trans (Eq.trans (ite_eq_left ?_) (contents j lt))
    change (a + word j).toNat < 0x4000000
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  have record (k : Nat) (lt : k < 2) :
      Span (Multisig.Seen permissions granted) (spot 55 + word (24 * k)) 24 := by
    have at_ : (spot 55 + word (24 * k)).toNat = 0x40001b8 + 24 * k := by
      rw [BitVec.toNat_add, spot_nat (by decide), word, BitVec.toNat_ofNat]
      omega
    exact seat_reach (by omega) fun x lo hi => .inl (.inr (by omega))
  have cases' : k = 0 ∨ k = 1 := by omega
  rcases cases' with rfl | rfl
  · exact {
      lined := by decide
      record := ⟨record 0 lt, board_word (k := 55) (by decide), board_word (k := 56) (by decide),
        board_word (k := 57) (by decide)⟩
      size := ⟨le_rfl, by change sig.length < _; omega, by change sig.length < _; omega⟩
      code := text (a := 0xc000) (bytes := sig) ⟨by decide, by change 0xc000 + _ ≤ _; omega⟩
        (Spend.SplitFixture.unlockingWith l.front) }
  exact {
    lined := by decide
    record := ⟨record 1 lt, board_word (k := 58) (by decide), board_word (k := 59) (by decide),
      board_word (k := 60) (by decide)⟩
    size := ⟨le_rfl, by change pk.length < _; omega, by change pk.length < _; omega⟩
    code := text (a := 0x9000) (bytes := pk) ⟨by decide, by change 0x9000 + _ ≤ _; omega⟩
      (Spend.SplitFixture.lockingWith l.front) }

/-- The engine of the example holds the transaction. -/
theorem spending (l : Fits ctx.tx.body i input sig pk) (index : ctx.index = i) :
    SpendGiven permissions ctx (spot 0) granted (board mark ctx.tx.body i input sig pk flags)
      (bif mark then 1 else 0) := by
  obtain ⟨spans, sized, lined, same⟩ := transaction (mark := mark) (flags := flags) l
  exact {
    tx := RV64.Legacy.spans_mono (fun x h => ⟨h.1, h.2.elim .inl fun near => .inr (.inr (.inl (by
      have at_ : (spot 0 + 8).toNat = 0x4000008 := by decide
      rw [BitVec.toNat_sub, at_] at near
      have := x.isLt
      omega)))⟩) spans
    lined := lined
    sized := sized
    body := same.symm
    own := seat_reach (by decide) fun x lo hi => .inr (.inr (.inl (by
      have at_ : (spot 0 + 72).toNat = 0x4000048 := by decide
      omega)))
    index := ⟨(board_word (k := 9) (by decide)).trans (by rw [index]; rfl), by
      have few : ctx.index < ctx.tx.body.inputs.val.length := index ▸ l.complete.valid
      rw [← same, Spend.TxRead.body_inputs] at few
      exact few⟩
    version := fixed_part (bif mark then 0x10000 else 0) 80 2 0 rfl (by cases mark <;> decide)
      (by decide) (by decide)
    mark := fixed_part (bif mark then 0x10000 else 0) 82 1 _ rfl (by cases mark <;> decide)
      (by decide) (by decide)
    cache := board_word (k := 11) (by decide) }

/-- The words of the engine at the start of the input script. -/
private theorem dawning (base : Memory) (i left right : Nat) :
    Dawning (engineWord mark base flags i left right) flags 0 0xc000 left where
  flags := rfl
  scripts := ⟨rfl, rfl⟩
  index := ⟨rfl, by decide⟩
  token := ⟨rfl, rfl, rfl⟩
  position := rfl
  main := ⟨rfl, rfl⟩
  alt := ⟨rfl, rfl⟩
  zero := by
    simp only [blanks, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The caller of the example has called Execute, and the loop can start. The
theorem holds for any further facts `extra` about the inputs. -/
theorem dawned {extra : (Word → Prop) → Memory → Prop}
    {steady : ∀ (I J : Word → Prop) (m heap : Memory), extra I m →
      (∀ x, I x → J x ∧ heap x = m x) → extra J heap}
    (l : Fits body i input sig pk) (checker : SignatureChecker) (parses : Spend.Parses sig)
    (deep : need + 256 ≤ depth) (small : depth ≤ 2 ^ 40)
    (view : Carried H depth (board mark body i input sig pk flags))
    (rich : sig.length * fee + spare ≤ H.room (board mark body i input sig pk flags))
    (facts : extra granted (board mark body i input sig pk flags)) :
    Called ⟨permissions, H, ⟨flags, .base, checker, sig⟩, scenery sig.length, extra, steady, fee,
      need, 0, 0⟩ (dawn depth spare) 0x400000 (arriving mark body i input sig pk flags f) :=
  entered (dawning _ i sig.length pk.length) (word_loaded l (field_mem (by simp [fields])))
    (listed l 0 (by decide)) checker parses (fun _ _ => ⟨rfl, .inl (board_word (k := 49)
      (by decide))⟩) deep small view rich facts

end BtcLean.Impl.ISA.X86.Model
