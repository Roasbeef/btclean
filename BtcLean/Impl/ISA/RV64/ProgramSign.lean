import BtcLean.Impl.ISA.RV64.OpCheckSigWitnessRun
import BtcLean.Impl.ISA.RV64.ScriptHashAtSign
import BtcLean.Impl.ISA.RV64.ScriptHashSignature
import BtcLean.Impl.ISA.RV64.ScriptHashSpendRun

/-!
  # The final OP_CHECKSIG of a P2WPKH spend on RV64

  Checked claims:
  * Every run from OP_CHECKSIG at the end of the key hash script returns to the
    caller of Execute.
  * Execute returns nil exactly when the independent check of the BIP143
    signature says yes.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Script (SpendContext)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.OpCheckSig (WitnessTools witnessCost)
open BtcLean.Impl.ISA.RV64.ScriptHash (AtSign SignInputs Tools checkArea)
open BtcLean.Impl.ISA.RV64.ScriptHash (signatureStepBy closeRun redeemCall)
open BtcLean.Impl.ISA.RV64.Digest (Service)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {post : State → Prop}
  {I J : Word → Prop} {m heap : Memory} {old g vm arr main ra data cap txs : Word}
  {bytes sig key : List UInt8} {flags : Script.Flags} {ctx : SpendContext}
  {slices : SigParse.Args} {step : State} {depth e fee ordinal count : Nat}

/-- What the last opcode and the end of the script take from the heap at
most. -/
def signCost (H : GoHeap) (V E : Service) (fee : Nat) : Nat :=
  witnessCost H V E fee + H.charge 1 + H.charge 24 + H.charge 24

/-- OP_CHECKSIG with the two items of the witness on the stack, and the end of
the key hash script. -/
theorem witnessSignRun (boxes : Boxes p lib H) (makes : GoType.Makes p lib H e)
    (parses : Ecdsa.Parses p lib H V) (target : MakesTarget p lib H)
    (classifies : Classifies p lib H E)
    (serves : WitnessTools p lib H V (fun x => p.readable x ∧ I x) e fee m)
    (cached : writerAssert.Cached p H step.mem)
    (hashes : CachedHashes (fun x => p.readable x ∧ I x) m (readLE m (vm + word 96) 8) ctx.tx.body)
    (amount : UInt64.ofBitVec (readLE m (vm + word 416) 8) = ctx.amount)
    (at_ : AtSign p H I J m heap old g vm arr main ra data cap bytes sig key slices depth 0 ordinal
      count (signCost H V E fee) step)
    (deep : 2008 + e ≤ depth) (aligned : vm.toNat % 8 = 0 ∧ main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440) (tools : Tools p I m)
    (size : bytes.length = 25) (byte : bytes[24]'(by omega) = 172)
    (images : OpCheckSig.Images p H I old S V E (checkArea old depth) g m)
    (depths : OpCheckSig.Depths p H S V E (checkArea old depth))
    (inputs : SignInputs p V I old vm txs flags ctx m m true)
    (plain : readLE m (vm + word 82) 1 = 0) (clean : readLE m (vm + word 0) 4 &&& 32 = 0)
    (keyRead : Span I slices.key key.length ∧ Span p.readable slices.key key.length ∧
      ∀ i (hi : i < key.length), m (slices.key + word i) = key[i].toBitVec)
    (sigRead : Span I slices.sig sig.length ∧ Span p.readable slices.sig sig.length ∧
      ∀ i (hi : i < sig.length), m (slices.sig + word i) = sig[i].toBitVec)
    (sizes : sig.length ≤ 520 ∧ key.length ≤ 520)
    (caps : (sig.length ≤ slices.sigCap ∧ slices.sigCap < 2 ^ 63) ∧
      key.length ≤ slices.keyCap ∧ slices.keyCap < 2 ^ 63) (even : ra &&& ~~~1 = ra)
    (next : ∀ u, u.pc = ra → u.regs 2 = old + 200 → u.regs 27 = g →
      ((u.regs 10 == 0) = true ↔
        Spend.checkSigAnswer flags ctx .witnessV0 bytes sig key = .ok true) →
      (∀ x, I x → u.mem x = m x) → Served p lib post u) :
    Served p lib post step := by
  have text (b : Word) (v : List UInt8) (read : Span I b v.length ∧ Span p.readable b v.length ∧
      ∀ i (hi : i < v.length), m (b + word i) = v[i].toBitVec) :
      Span J b v.length ∧ Span p.readable b v.length ∧
        ∀ i (hi : i < v.length), heap (b + word i) = v[i].toBitVec :=
    ⟨read.1.mono at_.wide, read.2.1, fun i hi =>
      (at_.frame.same _ (read.1.2 i hi)).trans (read.2.2 i hi)⟩
  have inputs1 := inputs.later at_.frame.same at_.wide at_.field
  have total := at_.room
  unfold signCost at total
  have w := at_.world
  refine signatureStepBy (slices := slices) (flags := flags) (ctx := ctx) (sig := sig) (key := key)
    (S := S) (V := V) (E := E) (K := fun t => writerAssert.Cached p H t.mem)
    (spent := witnessCost H V E fee) (budget := witnessCost H V E fee + H.charge 1)
    (answer := Spend.checkSigAnswer flags ctx .witnessV0 bytes sig key) (d := 0) makes
    (fun _ _ held run => serves.steady.served run held) cached w (by omega) aligned apart at_.script
    at_.ready (by decide) at_.limit (by omega) (by omega) byte (images.later at_.frame at_.wide)
    depths inputs1 ⟨at_.scripts.1, at_.scripts.2.1, at_.ready.fields.1, at_.scripts.2.2⟩ at_.list
    at_.keyItem at_.sigItem (text _ _ keyRead) (text _ _ sigRead) sizes caps (fun _ _ => le_rfl)
    (fun t held fr now field entry env slots frame left => ?_) (by omega) even
    (fun u ptr bit answer done own top => ?_) fun u failure err answer _ pc sp g' no kept => ?_
  · have same (x : Word) (mem : I x) : t.mem x = m x :=
      (fr.same x (at_.wide x mem)).trans (at_.frame.same x mem)
    have sub (x : Word) (mem : p.readable x ∧ I x) :
        (checkArea old depth).Input p H t.mem x :=
      (StackArea.Spared.mk (fr.off _ (at_.wide x mem.2)) (fr.safe _ (at_.wide x mem.2))).input mem.1
    have fields (off k : Nat) (fits : off + k ≤ 104 ∨ 384 ≤ off ∧ off + k ≤ 440) :
        readLE t.mem (vm + word off) k = readLE m (vm + word off) k :=
      (field off k fits).trans (at_.field off k fits)
    refine (OpCheckSig.checkSig_witness (ctx := ctx) rfl entry env slots frame
      (serves.now sub fun x mem => same x mem.2) ?_ held ?_ ?_ now rfl
      ((congrArg UInt64.ofBitVec (fields 416 8 (by decide))).trans amount) ?_ (by omega) parses
      boxes target classifies)
    · change e + 776 ≤ depth - 1232
      omega
    · change CachedHashes _ _ (readLE t.mem (vm + word 96) 8) _
      rw [fields 96 8 (by decide)]
      exact hashes.now sub fun x mem => same x mem.2
    · change (bytes.drop 0).length ≠ 22
      rw [List.drop_zero]
      omega
    · change ctx.index < _
      rw [← Spend.TxRead.body_inputs]
      exact (congrArg (fun b => ctx.index < b.inputs.val.length) now).mpr inputs.valid
  · have script1 := at_.script.rebase done.frame.same fun _ => id
    have after := done.after
    rw [show 24 + 1 = bytes.length from size.symm] at after
    have left := done.grown.room
    have fields (off k : Nat) (fits : off + k ≤ 104 ∨ 384 ≤ off ∧ off + k ≤ 440) :
        readLE u.mem (vm + word off) k = readLE m (vm + word off) k :=
      (done.engine off k (by omega) (by omega) (by omega) (by omega)).trans (at_.field off k fits)
    refine closeRun boxes done.world ((tools.after at_.frame at_.wide).after done.frame fun _ => id)
      script1 (by omega) (by decide) apart after
      ((done.engine 136 8 (by decide) (by decide) (by decide) (by decide)).trans at_.scripts.2.1)
      even (.inr ⟨?_, (fields 384 8 (by decide)).trans inputs.route.1.2.1,
        (fields 82 1 (by decide)).trans plain, rfl⟩)
      (by rw [fields 0 4 (by decide)]; exact clean) own top (by omega)
      fun v pc sp g' eq' kept => next v pc sp g' ?_ fun x mem =>
        (kept x (at_.wide x mem)).trans ((done.frame.same x (at_.wide x mem)).trans
          (at_.frame.same x mem))
    · exact (fields 392 8 (by decide)).trans_ne inputs.route.1.1
    · rw [eq', answer]
      cases bit <;> simp
  · refine next u pc sp g' ?_ fun x mem => (kept x (at_.wide x mem)).trans (at_.frame.same x mem)
    rw [answer]
    simpa using no

end BtcLean.Impl.ISA.RV64.WitnessKeyHash
