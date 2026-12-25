import BtcLean.Impl.ISA.RV64.EngineReached
import BtcLean.Impl.ISA.RV64.EngineReturns

/-!
  # btcd's NewEngine for a witness program on RV64

  The witness rule is active, and the output or the redeem script of a P2SH output has a
  witness program. The caller gives the cached hashes.

  Checked claims:
  * NewEngine stores the version and the program in the engine and is then ready to look for
    the spent output.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.FinalToken (nested_shape)
open BtcLean.Impl.ISA.Loop (scriptHash_plain)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext isPayToScriptHash pushEncoding witnessProgram?)

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea}
  {room i count ver : Nat} {m : Memory} {r : Nat → Word} {old : Word}
  {sig pk redeem program : List UInt8} {flags : Script.Flags} {ctx : SpendContext}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count sig.length}

namespace EngineCaller

/-- The caller has all that the end of the constructor needs. -/
theorem ending
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx)
    (fetch : Loaded live old m btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut
      (TextAccess p btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size))
    (cache : r 17 ≠ 0) : Ending p live respond old m r where
  setup := h.setup
  free := h.free
  apart := h.apart
  fetch := fetch
  parser := h.parser
  locking := ⟨pk, h.locking⟩
  top := h.top
  link := h.link
  cache := cache
  source := h.source
  stack := h.stack

/-- NewEngine finds a witness program in the output script. -/
theorem reaches_native
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx)
    (none' : sig = []) (on : flags.witness = true)
    (found : witnessProgram? pk = some (ver, program))
    (helper : BuildWitness.NativeImage p live m old) (present : r 10 ≠ 0) :
    ∃ vm pair main alt s, Reached false (words (word ver) (r 10 + 2) (word program.length)
      (r 12 + -2)) p live respond old vm pair main alt r m at_.script (word sig.length) at_.cap
        s := by
  subst none'
  obtain ⟨clean, push, minimal, active, p2sh⟩ := h.bits
  obtain ⟨on', observed, -⟩ := h.witness on
  have long : 2 < pk.length := by have := Program.size found; omega
  obtain ⟨vm, pair, main, alt, s, via, ready, args⟩ := reaches_program h.setup at_ clean
    push (Bool.eq_false_iff.mpr fun lock => by
      rw [scriptHash_plain lock] at found
      cases found) found h.top h.guard h.room_ h.objects h.apart
    h.free h.parser h.unlocking h.locking h.size h.stack h.allocations minimal
    (fun none => absurd ((active.mp none).symm.trans on) (by decide))
    (fun none => absurd ((p2sh.mp none).symm.trans on') (by decide)) observed helper present
    h.source
  exact ⟨vm, pair, main, alt, s, s, _, via, .inl rfl, ready, args,
    programModel_some h.locking long _ _ _ _ _ _ _, fun _ _ _ => program_holdsWith⟩

/-- NewEngine finds a witness program in the redeem script of a P2SH output. -/
theorem reaches_nested
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx)
    (only : sig = pushEncoding redeem) (lock : isPayToScriptHash pk = true)
    (found : witnessProgram? redeem = some (ver, program)) (on : flags.witness = true)
    (more : PushCode p live m old) (helper : BuildWitness.NativeImage p live m old)
    (answers : PushRuntime p live respond old r m (at_.script + 1) redeem.length) :
    ∃ vm pair main alt s c, Reached true (words (word ver) (at_.script + 3)
      (word program.length) c) p live respond old vm pair main alt r m at_.script
        (word sig.length) at_.cap s := by
  obtain ⟨clean, push, minimal, active, p2sh⟩ := h.bits
  obtain ⟨both, observed, -⟩ := h.witness on
  obtain ⟨deep, take⟩ := h.wrapped on lock
  obtain ⟨few, shape, -, pushes, final⟩ := nested_shape found
  rw [← only] at final pushes
  obtain ⟨vm, pair, main, alt, s, t, c, -, via, run, ready, args, some'⟩ :=
    NewEngine.reaches_nested h.setup at_ observed clean push minimal
      (fun none => absurd ((active.mp none).symm.trans on) (by decide))
      (fun none => absurd ((p2sh.mp none).symm.trans both) (by decide)) h.top h.objects h.engine
      h.array h.free deep h.parser h.scanner h.unlocking h.locking h.size lock h.short.1 pushes
      (scriptHash_plain lock) (final.symm ▸ found) (by rw [final]; exact only.trans shape)
      h.stack h.allocations helper take more (final.symm ▸ answers) h.source
  exact ⟨vm, pair, main, alt, t, c, s, _, via, .inr ⟨_, _, by rw [final]; exact few.2, run⟩, ready,
    args, nestedModel_some some', fun _ _ _ => nestedModel_holds⟩

end EngineCaller

end BtcLean.Impl.ISA.RV64.NewEngine
