import BtcLean.Impl.ISA.X86.EngineArguments
import BtcLean.Impl.ISA.X86.EngineProgramCalled
import BtcLean.Impl.ISA.X86.EngineProgramGiven
import BtcLean.Impl.ISA.X86.EngineVerdict
import BtcLean.Impl.ISA.X86.LoopNativeRun

/-!
  # The verdict of btcd for P2WPKH and P2WSH outputs on x86-64

  The caller calls NewEngine and then Execute. The witness script of a P2WSH output can be any
  script, and the witness can have any number of items.

  Checked claims:
  * For every spend of an output with a version-zero witness program and an empty input script,
    NewEngine returns an engine.
  * Execute on this engine returns a nil error if and only if the full Script check accepts
    the spend.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (invoke)
open BtcLean.Impl.ISA.X86.Loop (Fees ProgramCalls ProgramImage ProgramInputs
  execute_native_accepts headless_covers programJob program_headless taken)
open BtcLean.Script
open BtcLean.Serialize

/-- What Execute needs for a witness program besides the supplies for every spend. -/
structure WitnessSupplies (p : Permissions) (lib : Library) (H : GoHeap) (f : Fees)
    (I : Word → Prop) (m : Memory) : Prop where
  /-- The code between two scripts. -/
  image : PayToHash.Image p I m
  /-- The code of the witness signature hash. -/
  digest : Loop.WitnessImage p I m
  /-- The code of verifyWitnessProgram. -/
  verify : ProgramImage p I m
  /-- The runtime functions that verifyWitnessProgram calls. -/
  calls : ProgramCalls p lib H f.stack
  /-- The serializer of the signature hash. -/
  wires : WireCalls p lib H f.stack f.wire
  /-- The double hash of the serialized fields. -/
  sums : ShaCalls p lib H f.stack f.wire

variable {p : Permissions} {live I J : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags} {old fs ra vm pair main alt : Word}
  {i count room : Nat} {sig pk program : List UInt8} {flags : Script.Flags}
  {ctx : SpendContext} {lib : Library} {fee : Fees} {base F need spare c : Nat} {wit : Word}
  {items : List Item} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin} {hash : Bool}
  {s : State} {g : Option ProgramWords} {o : Word × Word} {x : Word} {sc : Word}
  {C : (Word → Prop) → Memory → Word → Prop}

/-- The engine and its inputs hold the spend, also for the witness rules. These facts do not need
the header of the main stack. The mark of the engine is 1 for a P2SH output. The engine has the
hashes for version zero if `cached` is so. The engine holds the signature cache `sc` of the
caller, and `C` allows it for all inputs and memories that keep the inputs `I` and their bytes. -/
theorem EngineBase.witness_facts {cached : Prop}
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sig.length}
    (h : EngineBase p live I respond a m r f old fs ra (pk := pk) at_ flags ctx sc)
    (image : Loop.LoopImage p I m) (more : WitnessSupplies p lib H fee I m)
    (w : WitnessArguments p I m r ctx wit items room)
    (ret : Rested hash I vm pair main alt r x m at_.script (word sig.length)
      at_.cap s g o) (arrival : Loop.Arrival p H a (r 14) J vm pair main alt s.mem)
    (wide : ∀ x, I x → J x) (pl : Place) (at₁ : pl.vm = vm) (at₂ : pl.table = pair)
    (two : pl.count = 2)
    (hashes : cached → x ≠ 0 ∧ CachedHashes (Seen p J) s.mem x ctx.tx.body)
    (held : ∀ K heap, (∀ x, I x → K x ∧ heap x = m x) → C K heap sc) :
    ProgramInputs p ctx pl (given sig pk at_.script at_.cap r) (headless vm (taken vm pair J)) s.mem
      (bif hash then 1 else 0) cached sc C := by
  have whole := headless_covers arrival ret.separate fun _ h => h
  have cover := headless_covers arrival ret.separate wide
  have kept : ∀ x, I x → headless vm (taken vm pair J) x ∧ s.mem x = m x := fun x mem =>
    ⟨cover.old x mem, ret.same x mem⟩
  exact {
    inputs := h.facts_inBy image ret arrival cover pl at₁ at₂ two held
    image := more.image.steady kept
    digest := more.digest.steady kept
    verify := more.verify.steady kept
    given := fun yes => by
      rw [at₁]
      exact witness_given_in w ret arrival cover (hashes yes).1
        ((hashes yes).2.now (fun y seen => ⟨seen.1, whole.old y seen.2⟩) fun _ _ => rfl) }

/-- For a spend of an output with a version-zero witness program and an empty input script, Execute
agrees with the full Script check on every engine that NewEngine returns. The caller passes the
signature cache `sc`, and CheckSignature meets its contract for the caches that `C` allows. -/
theorem EngineBase.native_runs
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length}
    (h : EngineBase p live I respond a m r f old fs ra (sig := []) (pk := pk) at_ flags
      ⟨coins.map Coin.output, i, tx⟩ sc)
    (g : Supplies p lib H a fee I m tx.body base F need) (more : WitnessSupplies p lib H fee I m)
    (w : WitnessArguments p I m r ⟨coins.map Coin.output, i, tx⟩ wit items room)
    (hashes : x ≠ 0 ∧ CachedHashes (Seen p J) s.mem x tx.body)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (long : 1000 < items.length → LongWitness p lib H fee.stack items.length c)
    (rich : 10000 * F + 4 * H.charge 24 + WitnessStart.startCost H (2 * F) c ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = []) (right : coin.output.scriptPubKey.code.val = pk)
    (found : witnessProgram? pk = some (0, program)) (active : flags.witness = true)
    (ret : Rested false I vm pair main alt r x m at_.script
      (word ([] : List UInt8).length) at_.cap s (some (nativeWords r 0 program.length)) o)
    (arrival : Loop.Arrival p H a (r 14) J vm pair main alt s.mem) (wide : ∀ x, I x → J x)
    (enough : 10000 * F + spare ≤ H.room s.mem)
    (held : ∀ K heap, (∀ x, I x → K x ∧ heap x = m x) → C K heap sc)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H fee.stack fee.check K heap →
      SigCache.Checks p lib H (120 + fee.stack) fee.check K heap (C K heap)) :
    Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  obtain ⟨shape, low, high⟩ := program_shape found
  have fits := h.scripts.2.1
  obtain ⟨text, read⟩ : Span (Seen p I) (r 0 + 2) program.length ∧
      ∀ j (lt : j < program.length), m (r 0 + 2 + word j) = program[j].toBitVec := by
    have whole : Span (Seen p I) (r 0) pk.length := ⟨fits, fun j lt =>
      ⟨((h.locking.access.lookup j lt).2.2.1.2 j lt).2, h.scripts.2.2 j lt⟩⟩
    exact tail_text (front := [0, UInt8.ofNat program.length]) shape whole h.locking.contents
  have away : r 0 + 2 ≠ 0 := fun zero => by
    have := congrArg BitVec.toNat zero
    rw [BitVec.toNat_add] at this
    change ((r 0).toNat + 2) % 2 ^ 64 = 0 at this
    have size : pk.length = program.length + 2 := congrArg List.length shape
    omega
  have A := h.program_given (spare := spare) (ra := ra) (cap := r 1 + -2)
    (j := (programJob p H flags ⟨coins.map Coin.output, i, tx⟩ ⟨vm, main, alt, pair, 2, 0, 0, 0, 0,
      1003⟩ (given [] pk at_.script at_.cap r) F (need + 248) 0 True sc C).script
        (given [] pk at_.script at_.cap r) 1) w long ret arrival wide text read
    ⟨away, by omega⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
    (program_headless (H := H) (flags := flags) (fee := F) (need := need + 248) (sc := sc) (C := C))
  have ready := h.program_called (fee := F) (need := need + 248) (spare := spare)
    (grow := 0) (sign := 0)
    (extra := fun J heap => ProgramInputs p ⟨coins.map Coin.output, i, tx⟩
      ⟨vm, main, alt, pair, 2, 0, 0, 0, 0, 1003⟩ (given [] pk at_.script at_.cap r) (headless vm J)
        heap 0 True sc C)
    found ret arrival wide (SpendContext.signatureChecker ⟨coins.map Coin.output, i, tx⟩ none none)
    g.deep
    (by have := h.short.2; have := Nat.mul_le_mul_right F this; omega)
    (h.witness_facts g.image more w ret arrival wide ⟨vm, main, alt, pair, 2, 0, 0, 0, 0, 1003⟩ rfl
      rfl rfl (fun _ => hashes) held)
    (steady := fun _ _ _ _ h same => h.thin same)
  refine (execute_native_accepts (base := base) (F := F) (need := need) (c := c)
    (S := given [] pk at_.script at_.cap r) (pl := ⟨vm, main, alt, pair, 2, 0, 0, 0, 0, 1003⟩)
    (w := opening a r vm pair J spare) g.runtime more.calls more.wires more.sums rfl rfl rfl ?_
    g.more copy ordered selected spent left.symm right.symm w.same rfl found active ⟨rfl, rfl⟩
    h.area.2 rich A ready checks).mono fun t done => h.judged done.run done.verdict
  refine fun version pl' script _ at₁ small => g.price _ rfl rfl (fun J heap h => ?_) small le_rfl
    le_rfl
  have := h.whole.inputs.spend.body
  rw [← at₁] at this
  exact this.symm

/-- For every spend of an output with a version-zero witness program and an empty input script,
NewEngine returns an engine, and Execute agrees with the full Script check. The caller passes the
signature cache `sc`, with the conditions of `native_runs`. -/
theorem EngineCaller.native_spends
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length}
    (h : EngineCaller p live I respond H a (10000 * F + spare) m r f old fs ra (sig := [])
      (pk := pk) at_ flags ⟨coins.map Coin.output, i, tx⟩ sc)
    (g : Supplies p lib H a fee I m tx.body base F need) (more : WitnessSupplies p lib H fee I m)
    (w : WitnessArguments p I m r ⟨coins.map Coin.output, i, tx⟩ wit items room)
    (hashes : HashArguments p I m r ⟨coins.map Coin.output, i, tx⟩ 0)
    (arguments : FetchArguments m r old) (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (long : 1000 < items.length → LongWitness p lib H fee.stack items.length c)
    (rich : 10000 * F + 4 * H.charge 24 + WitnessStart.startCost H (2 * F) c ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = []) (right : coin.output.scriptPubKey.code.val = pk)
    (found : witnessProgram? pk = some (0, program)) (active : flags.witness = true)
    (present : r 0 ≠ 0)
    (held : ∀ K heap, (∀ x, I x → K x ∧ heap x = m x) → C K heap sc)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H fee.stack fee.check K heap →
      SigCache.Checks p lib H (120 + fee.stack) fee.check K heap (C K heap)) :
    ∃ vm pair main alt s, Built false p live respond old fs vm pair main alt r f m at_.script
        (word ([] : List UInt8).length) at_.cap s (some (nativeWords r 0 program.length)) ∧
      Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  obtain ⟨vm, pair, main, alt, s, ret⟩ := h.returns_program found active present arguments
  obtain ⟨arrival, enough⟩ := h.later vm pair main alt s _ ((program_ordinary found).symm ▸
    (Bool.and_false _).symm ▸ ret)
  have rested := h.rested ret.done
  exact ⟨vm, pair, main, alt, s, ret, h.native_runs g more w (hashes.after rested.same fun _ h => h)
    copy long rich ordered selected spent left right found active rested arrival
    (fun _ h => h) enough held checks⟩

end BtcLean.Impl.ISA.X86.NewEngine
