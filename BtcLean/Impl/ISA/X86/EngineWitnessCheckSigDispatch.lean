import BtcLean.Impl.ISA.X86.EngineWitnessEqualFinished
import BtcLean.Impl.ISA.X86.ExecuteCheckSigStep

/-!
  # The x86-64 btcd CHECKSIG call after a matching commitment

  Checked claims:
  * The final script byte reaches the linked handler at ordinal
    four, with total charge four and no locking bytes left.
  * Both original operands are still readable from scriptSig.
    No signature encoding or verification result is assumed.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

/-- The selected CHECKSIG branch starts at the reached Step. It carries
a nil data slice, the final opcode record and the two original stack slots. -/
def CheckSigCall (m : Memory) (sig h : List UInt8) (signature key : Script.Token)
    (z a : State) : Prop :=
  let pk := Script.payToPubKeyHashScript h
  CheckSigPath permissions live m old 0 (window 0) (window 2)
    0x7318 0x5000 0x6000 0x9000 1 pk 24 25 2 3 4 z a ∧
  a.pc = btcdAMD64OpcodeCheckSigBase ∧
  readLE a.mem (a.regs 4) 8 = btcdAMD64DispatchOpcodeBase + 2543 ∧
  readLE a.mem (window 0 + 376) 8 = 4 ∧ readLE a.mem (window 0 + 160) 8 = 4 ∧
  Btcd.RiscV.Tokenizer.signed32 (readLE a.mem (window 0 + 204) 4) = 25 ∧
  pk.drop 25 = [] ∧
  SliceAt a.mem (window 0 + 288) (window 2) 2 1003 ∧
  PushItem permissions a.mem (window 2) 0xc000 sig.length 0 sig.length 0 signature ∧
  PushItem permissions a.mem (window 2) 0xc000 sig.length signature.byteSize sig.length 1 key

/-- The active Step reads the actual final locking byte and preserves
both unlocking slices through its charged dispatch and the direct CALL. -/
theorem CheckReady.dispatchWith {arg : Word} (check : CheckReady m sig h signature key result z)
    (last : z.mem (0x9000 + word 24) = 172) (origin : HashOriginWith m i arg sig h heap)
    (env : Setup permissions live old m) (images : Images permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h))
    (code : DispatchImages permissions live old m) (size : h.length = 20) :
    ∃ a, CheckSigCall m sig h signature key z a := by
  obtain ⟨_, ready, first, second⟩ := check
  obtain ⟨_, _, _, _, ret, _⟩ := origin
  have clear := (objectsClear ret apart).1
  have away := (Split.callsAt _ _ _ _ _ ret).1
  obtain ⟨_, _, _, _, success⟩ := id ret
  have bound := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have op : (Script.payToPubKeyHashScript h)[24]'ready.remaining.1 = 172 := by
    rw [ready.kept.byte ctx.backing ctx.outside.1 ready.remaining.1,
      ctx.contents 24 ready.remaining.1] at last
    exact UInt8.toBitVec_inj.mp last
  obtain ⟨_, a, path⟩ := PushReady.checkSig (capacity := word 25) (count := 3)
    ready (.of success) env images image ctx code stackClear clear away bound (by decide)
    (by decide) Dup.frame op
  obtain ⟨u, w, _, _, charged, _, call⟩ := id path
  have length : (word sig.length).toNat = sig.length := by
    have limit := lt_of_le_of_lt src.fits src.limit
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have keep {pos j : Nat} {token : Script.Token} (small : j < 2)
      (item : PushItem permissions z.mem (window 2) 0xc000 sig.length pos sig.length j token) :
      PushItem permissions a.mem (window 2) 0xc000 sig.length pos sig.length j token := by
    have copy := fun h => PushItem.keep (token := token) (pos := pos) (main := window 2)
      (d := j) h src ready.kept call.kept
    rw [length] at copy
    exact copy item fun off k fits => call.previous off k (by omega)
  refine ⟨a, path, call.pc, call.link, (call.engine 376 8 (by decide)).trans charged.charged,
    (call.engine 160 8 (by decide)).trans charged.position,
    ?_, List.drop_eq_nil_of_le (keyHashLength size).le,
    ⟨(call.engine 288 8 (by decide)).trans charged.header.1,
      (call.engine 296 8 (by decide)).trans charged.header.2.1,
      (call.engine 304 8 (by decide)).trans charged.header.2.2⟩,
    keep (by decide) first, keep (by decide) second⟩
  rw [show window 0 + 204 = window 0 + word 204 from rfl, call.engine 204 4 (by decide)]
  exact charged.next.view.cursor

/-- The clear-flags caller dispatches CHECKSIG on the same two operands. -/
theorem CheckReady.dispatch (check : CheckReady m sig h signature key result z)
    (last : z.mem (0x9000 + word 24) = 172) (origin : HashOrigin m i sig h heap)
    (env : Setup permissions live old m) (images : Images permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h))
    (code : DispatchImages permissions live old m) (size : h.length = 20) :
    ∃ a, CheckSigCall m sig h signature key z a :=
  CheckReady.dispatchWith check last origin.clear env images image src ctx code size

/-- The same selected input, hash services and comparison reach the
last opcode for each admitted scratch state. -/
def CheckSigDispatch (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  let m := DigestLayout.memory i count sig (Script.payToPubKeyHashScript h)
  EqualThrough i count sig h signature key fun u =>
    ∀ left right : Memory, ∃ y result z a, VerifiedEqual m sig h signature key u y left right ∧
      EqualReturns y result ∧ CheckReady m sig h signature key result z ∧
      CheckSigCall m sig h signature key z a

/-- A matching key hash reaches the actual CHECKSIG entry. This
stops before fetching an instruction from the signature handler. -/
theorem checkSigDispatch (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    CheckSigDispatch i count sig h signature key := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have short := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have ok := DigestLayout.ordered valid fit small short
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses small
  have ctx := Split.parsed (data := 0x9000) (by decide) (by decide)
    (SplitFixture.locking ok) (keyHashParses size) short
  rw [keyHashLength size] at ctx
  apply HashThrough.continueWith (equalFinished valid fit unlock size)
  rintro _ _ _ _ ⟨origin, t, v, out, z, back, kept, via, ready, items,
    pushed, trace, again, operands, code, s, step, last, u, call, test, responses⟩
  refine ⟨origin, t, v, out, z, back, kept, via, ready, items, pushed, trace, again, operands,
    code, s, step, last, u, call, test, fun left right => ?_⟩
  obtain ⟨y, result, done, run, endpoint⟩ := responses left right
  rw [EqualEndpoint, ite_eq_left same] at endpoint
  obtain ⟨w, check, byte⟩ := endpoint
  obtain ⟨a, entry⟩ := check.dispatch byte origin (DigestLayout.setup ok)
    (DigestLayout.executeCode ok) (DigestLayout.parser ok) src ctx (DigestLayout.dispatchCode ok)
    size
  exact ⟨y, result, w, a, done, run, check, entry⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
