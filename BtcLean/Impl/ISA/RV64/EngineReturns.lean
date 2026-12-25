import BtcLean.Impl.ISA.LoopRedeem
import BtcLean.Impl.ISA.RV64.EngineCaller
import BtcLean.Impl.ISA.RV64.EngineParseComplete
import BtcLean.Impl.ISA.RV64.EngineRedeem

/-!
  # The returns of btcd's NewEngine without a witness program on RV64

  Checked claims:
  * NewEngine returns an engine and a nil error for every spend without a witness and
    without a witness program. For a P2SH output the input script must have only
    pushes, and under the witness rule the redeem script must be no witness program.
  * It does so also for an output with a native witness program and an empty input
    script. Then the engine holds the version and the program.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop (scriptHash_plain)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext isPayToScriptHash isPushOnly witnessProgram?)

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea}
  {room i count ver : Nat} {m : Memory} {r : Nat → Word}
  {old vm pair main alt script len cap : Word}
  {sig pk program : List UInt8} {flags : Script.Flags} {ctx : SpendContext} {s : State}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count sig.length}

/-- The return for two scripts without the P2SH mark. -/
theorem Returned.built (calm : ∀ s, rest s s)
    (h : Returned p live respond old vm pair main alt r m script len cap s) :
    Built false (fun _ => 0) rest p live respond old vm pair main alt r m script len cap s := by
  obtain ⟨before, via, ret, last, ok⟩ := h
  have data := ok.2.2.2.2.2.2.2.2.2
  exact ⟨before, before, _, via, calm _, ret, last, ok, completed_holds.same data.bytes⟩

/-- The return with the P2SH mark. -/
theorem ReturnedHash.built (calm : ∀ s, rest s s)
    (h : ReturnedHash p live respond old vm pair main alt r m script len cap s) :
    Built true (fun _ => 0) rest p live respond old vm pair main alt r m script len cap s := by
  obtain ⟨before, via, ret, last, ok, -⟩ := h
  have data := ok.2.2.2.2.2.2.2.2.2
  exact ⟨before, before, _, via, calm _, ret, last, ok, completed_holds.marked.same data.bytes⟩

namespace EngineCaller

/-- The stack is deep enough for the calls of NewEngine. -/
theorem room_
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx) :
    (readLE m (r 27 + 16) 8).toNat < (old + 128).toNat := by
  have low := h.unlocking.access.layout.read.1
  have high := h.setup.read.1
  have guard := h.parser.room
  have eq := congrArg BitVec.toNat (child_top old)
  rw [BitVec.toNat_add] at eq ⊢
  change ((child old).toNat + 224) % 2 ^ 64 = old.toNat at eq
  change _ < (old.toNat + 128) % 2 ^ 64
  omega

/-- The engine and the pair lie outside all frames. -/
theorem apart
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx)
    (vm pair : Word) (t : State) (via : ViaPair p live respond old vm pair r m t) :
    Clear old vm 440 ∧ Clear old pair 48 := by
  obtain ⟨u, one, -⟩ := id via
  exact ⟨h.engine vm u one, h.array vm pair t via⟩

/-- NewEngine returns a new engine without a witness program. For a spend of a P2SH
output the input script must have only pushes. If the witness rule is on, then there
must be no witness, and no witness program in the output or in the redeem script. -/
theorem returns
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx)
    (calm : ∀ s, rest s s) (some' : sig ≠ [] ∨ pk ≠ [])
    (hash : (flags.p2sh && isPayToScriptHash pk) = true → isPushOnly sig = true)
    (plain : flags.witness = true → witnessProgram? pk = none ∧ ctx.tx.inputWitness i = [] ∧
      (isPayToScriptHash pk = true → witnessProgram? (FinalToken.last sig).data = none)) :
    ∃ vm pair main alt s, Built (flags.p2sh && isPayToScriptHash pk) (fun _ => 0) rest p live
      respond old vm pair main alt r m at_.script (word sig.length) at_.cap s := by
  obtain ⟨clean, push, minimal, active, p2sh⟩ := h.bits
  have empty {l : List UInt8} (small : l.length ≤ 10000) (eq : word l.length = 0) : l = [] := by
    have := congrArg BitVec.toNat eq
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact List.length_eq_zero_iff.mp this
  have full : word sig.length ≠ 0 ∨ r 11 ≠ 0 := by
    rw [h.size]
    exact some'.imp (fun no eq => no (empty h.short.1 eq)) fun no eq => no (empty h.short.2 eq)
  cases both : flags.p2sh && isPayToScriptHash pk with
  | true =>
    have pushes := hash both
    obtain ⟨on, lock⟩ := Bool.and_eq_true_iff.mp both
    have set : ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ (0 : Word) := fun none =>
      absurd ((p2sh.mp none).symm.trans on) (by decide)
    cases wit : flags.witness with
    | false =>
      obtain ⟨vm, pair, main, alt, s, ret⟩ := returns_hash h.setup at_ clean push set h.top
        h.objects h.engine h.array h.free h.parser h.scanner h.unlocking h.locking h.size lock
        h.short.1 pushes h.stack h.allocations minimal (active.mpr wit) h.source h.link
      exact ⟨vm, pair, main, alt, s, ret.built calm⟩
    | true =>
      obtain ⟨-, observed, code⟩ := h.witness wit
      obtain ⟨deep, take⟩ := h.wrapped wit lock
      obtain ⟨native, unseen, nested⟩ := plain wit
      rw [unseen] at observed
      obtain ⟨vm, pair, main, alt, s, ret⟩ := returns_redeem h.setup at_ observed clean push minimal
        (fun none => absurd ((active.mp none).symm.trans wit) (by decide)) set h.top h.objects
        h.engine h.array h.free deep h.parser h.scanner h.unlocking h.locking h.size lock h.short.1
        pushes native (nested lock) h.stack h.allocations code take h.source h.link
      exact ⟨vm, pair, main, alt, s, ret.built calm⟩
  | false =>
    have other : ((r 15).truncate 32).zeroExtend 64 &&& 1 = (0 : Word) ∨
        isPayToScriptHash pk = false := (Bool.and_eq_false_iff.mp both).imp_left p2sh.mpr
    cases wit : flags.witness with
    | false =>
      obtain ⟨vm, pair, main, alt, s, ret⟩ := returns_unlessHash h.setup at_ full clean push other
        h.top h.guard h.room_ h.objects h.apart h.free h.parser h.unlocking h.locking h.size
        h.short.1 h.short.2 h.stack h.allocations minimal (active.mpr wit) h.source h.link
      exact ⟨vm, pair, main, alt, s, ret.built calm⟩
    | true =>
      obtain ⟨on, observed, code⟩ := h.witness wit
      rw [(plain wit).2.1] at observed
      have set : ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ (0 : Word) := fun none =>
        absurd ((p2sh.mp none).symm.trans on) (by decide)
      obtain ⟨vm, pair, main, alt, s, ret⟩ := returns_witnessAbsent h.setup at_ full clean push
        (other.resolve_left set) (plain wit).1 h.top h.guard h.room_ h.objects h.apart h.free
        h.parser h.unlocking h.locking h.size h.short.1 h.short.2 h.stack h.allocations minimal
        (fun none => absurd ((active.mp none).symm.trans wit) (by decide)) set observed code
        h.source h.link
      exact ⟨vm, pair, main, alt, s, ret.built calm⟩

/-- For an output with a native witness program NewEngine returns an engine with this
program. The caller must give the cached hashes, and it gives no list of the spent
outputs. -/
theorem returns_native
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx)
    (calm : ∀ s, rest s s) (none' : sig = []) (on : flags.witness = true)
    (found : witnessProgram? pk = some (ver, program))
    (helper : BuildWitness.NativeImage p live m old)
    (fetch : Loaded live old m btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut
      (TextAccess p btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size))
    (present : r 10 ≠ 0) (cache : r 17 ≠ 0) (fetcher : r 9 = 0) :
    ∃ vm pair main alt s, Built false (words (word ver) (r 10 + 2) (word program.length)
      (r 12 + -2)) rest p live respond old vm pair main alt r m at_.script (word sig.length)
        at_.cap s := by
  subst none'
  obtain ⟨clean, push, minimal, active, p2sh⟩ := h.bits
  obtain ⟨on', observed, -⟩ := h.witness on
  obtain ⟨vm, pair, main, alt, before, s, via, ret, last, ok⟩ := returns_program h.setup at_ clean
    push (Bool.eq_false_iff.mpr fun lock => by
      rw [scriptHash_plain lock] at found
      cases found) found h.top h.guard h.room_ h.objects h.apart
    h.free h.parser h.unlocking h.locking h.size h.stack h.allocations minimal
    (fun none => absurd ((active.mp none).symm.trans on) (by decide))
    (fun none => absurd ((p2sh.mp none).symm.trans on') (by decide)) observed helper fetch present
    cache fetcher h.source h.link
  have data := ok.2.2.2.2.2.2.2.2.2
  exact ⟨vm, pair, main, alt, s, before, before, _, via, calm _, ret, last, ok,
    program_holds.same data.bytes⟩

end EngineCaller

end BtcLean.Impl.ISA.RV64.NewEngine
