import BtcLean.Impl.ISA.CachedHashes
import BtcLean.Impl.ISA.GoReads
import BtcLean.Impl.ISA.RV64.SegwitTools
import BtcLean.Impl.ISA.Spend.BodyScripts

/-!
  # The BIP143 signature hash for the signature opcodes of btcd on RV64

  Checked claims:
  * Every call of calcWitnessSignatureHashRaw with a transaction, its cached
    hashes and a script code returns a new buffer with the signature hash of
    the Script rule. The script code must not have the form of a P2WPKH
    program, which btcd replaces with the P2PKH script.
-/

namespace BtcLean.Impl.ISA.RV64.SegwitHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Args)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Sized Aligned body count)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (witnessV0Body)

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth e fee i : Nat}
  {I : Word → Prop} {start : Memory} {v : Args} {code : List UInt8} {s : State}

/-- A decoded list lies at its address. -/
private theorem stored_argument {m : Memory} {at_ len : Word} {bytes : List UInt8}
    (value : ShaReply.argument m at_ len = bytes) : Stored at_ bytes m := by
  intro i hi
  subst value
  simp [ShaReply.argument]

/-- What one call takes from the heap at most. -/
def cost (H : GoHeap) (fee : Nat) : Nat := H.charge 32 + hashing H fee

/-- The function returns the BIP143 signature hash in a new buffer. -/
theorem digest_run (pc : s.pc = here) (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (frame : GoFrame p H ⟨s.regs 2, depth, 72⟩ (s.regs 27) I start s.mem)
    (tools : Tools p lib H e fee I start) (deep : 576 + e ≤ depth) (passes : Passes v s.regs)
    (source : Source p H ⟨s.regs 2, depth, 72⟩ s.mem v.script code.length)
    (stored : Stored v.script code s.mem)
    (size : v.size = word code.length ∧ code.length ≤ v.cap.toNat ∧ v.cap.toNat < 2 ^ 63 ∧
      code.length < 2 ^ 59)
    (spans : Spans (Reads p H ⟨s.regs 2, depth, 72⟩ s.mem) s.mem v.tx) (sized : Sized s.mem v.tx)
    (lined : Aligned s.mem v.tx) (index : v.index = word i ∧ i < count s.mem (v.tx + 8))
    (hashes : CachedHashes (Reads p H ⟨s.regs 2, depth, 72⟩ s.mem) s.mem v.hashes
      (body s.mem v.tx))
    (other : ¬WitnessScriptCode.KeyHash code) (cached : writerAssert.Cached p H s.mem)
    (room : cost H fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ (t.regs 11 = 32 ∧ t.regs 12 = 32 ∧ t.regs 13 = 0) ∧
      (Span p.readable (t.regs 10) 32 ∧ (∀ j < 32, ¬H.live s.mem (t.regs 10 + word j)) ∧
        ∀ j < 32, H.live t.mem (t.regs 10 + word j)) ∧
      Stored (t.regs 10) (witnessV0Body code (UInt64.ofBitVec v.amount) (body s.mem v.tx) i
        v.hashType).val t.mem ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 64)] (cost H fee) s.mem t.mem) s := by
  have wide := frame.rebase.protect (J := Reads p H ⟨s.regs 2, depth, 72⟩ s.mem)
    (fun x h => h.2.2) fun x h => h.2.1
  have both {b : Word} {n : Nat} (h : Span (Reads p H ⟨s.regs 2, depth, 72⟩ s.mem) b n) :
      Span p.readable b n ∧
        Span (fun x => I x ∨ Reads p H ⟨s.regs 2, depth, 72⟩ s.mem x) b n :=
    ⟨h.mono fun _ r => r.1, h.mono fun _ => .inr⟩
  have now := tools.now (J := fun x => I x ∨ Reads p H ⟨s.regs 2, depth, 72⟩ s.mem x)
    (fun _ => .inl) frame.same
  have code' (t) (mem : t ∈ texts) := now.texts t mem
  have env : Segwit.Env p lib H (depth - 432)
      (fun x => I x ∨ Reads p H ⟨s.regs 2, depth, 72⟩ s.mem x) s.mem e fee v code i := {
    code := code' _ (by simp [texts])
    jump := code' _ (by simp [texts])
    object := code' _ (by simp [texts])
    append := code' _ (by simp [texts])
    varBytes := code' _ (by simp [texts])
    types := now.types
    makes := now.makes
    sha := now.sha
    wire := now.wire
    nested := by omega
    driver := now.driver
    tables := now.tables
    output := fun t mem => code' t (List.mem_append_right _ mem)
    tx := spans.mono fun _ r => ⟨r.1, .inr r⟩
    short := fun j lt => (sized.lock lt).trans (by decide)
    full := sized.full
    lined := lined
    index := index
    hashes := both hashes.span
    script := both source.reads
    size := size
    bytes := ShaReply.reads rfl (by omega) stored }
  refine (run env (hashes.hashed rfl) (code' _ (by simp [texts])) (by omega) wide pc even passes
    cached room).mono fun t ⟨back, o, t10, t11, t12, t13, _, own, fresh, bytes, effect⟩ => ?_
  subst t10
  refine ⟨back, ⟨t11, t12, t13⟩, ⟨own.read, fresh, fun j lt => (own.safe.2 j lt).live⟩, ?_, effect⟩
  rw [digest_eq env, WitnessScriptCode.expand, ite_eq_right other] at bytes
  exact stored_argument bytes

end BtcLean.Impl.ISA.RV64.SegwitHash
