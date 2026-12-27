import BtcLean.Impl.ISA.X86.EngineLateReturned
import BtcLean.Impl.ISA.X86.EngineLaterVerdict
import BtcLean.Impl.ISA.X86.EngineNestedCalled

/-!
  # NewEngine computes the hashes for its caller on x86-64

  Checked claims:
  * For every witness program, NewEngine returns an engine with new hashes if its
    caller passes none. The program is in the output script or in the redeem
    script of a P2SH output.
  * The memory of this engine is ready for Execute.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop (scriptHash_plain)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open BtcLean.Serialize

/-- Where NewEngine starts to compute the hashes, the thread base, the goroutine and the inputs of
the caller are the same as at its call. -/
def KeepsCaller (I : Word → Prop) (fs : Word) (r : Nat → Word) (m : Memory) (w : State) : Prop :=
  w.fsBase = fs ∧ w.regs 14 = r 14 ∧ ∀ y, I y → w.mem y = m y

/-- NewEngine has found the witness program `g`. From there it computes the hashes and returns the
engine `vm`. -/
def OpensLate (hash : Bool) (p : Permissions) (lib : Library) (live I : Word → Prop)
    (respond : State → Option State) (H : GoHeap) (a : StackArea) (room : Nat)
    (sp fs vm pair main alt : Word) (r : Nat → Word) (f : Flags) (m : Memory)
    (script len cap : Word) (g : ProgramWords) (outs : List TxOut) (most : Nat) (body : TxBody) :
    Prop :=
  ∃ s w, ViaStacks p live respond sp fs vm pair main alt r f m s ∧ Rest p respond s w ∧
    w.pc = btcdAMD64NewEngineBase + 2063 ∧ KeepsCaller I fs r m w ∧
    Served p lib (fun t => ∃ q x J, ReturnedLate p H a I J room hash vm pair main alt r m script len
      cap g outs most body q x t) w

variable {p : Permissions} {lib : Library} {live I : Word → Prop} {respond : State → Option State}
  {H : GoHeap} {a : StackArea} {room : Nat} {m : Memory} {r : Nat → Word} {f : Flags}
  {old fs ra method : Word} {outs : List TxOut} {e fee most dear bulk : Nat}
  {answer : OutPoint → Option TxOut} {i count ver : Nat} {sig pk redeem program : List UInt8}
  {flags : Script.Flags} {ctx : SpendContext} {sc : Word}

/-- The state before the hashes keeps the facts of the caller. -/
private theorem EngineBase.keeps_caller
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sig.length}
    (h : EngineBase p live I respond a m r f old fs ra (pk := pk) at_ flags ctx sc)
    {model : Memory} {vm pair script len cap main alt : Word} {w : State}
    (ready : ReadyToLook model p live old fs vm pair m r script len cap main alt w) :
    KeepsCaller I fs r m w := by
  obtain ⟨⟨-, -, -, thread, base, -, -, -, -, -, data⟩, -⟩ := ready
  exact ⟨base, thread, h.same data.kept⟩

/-- For every witness program in the output script, NewEngine returns an engine with new hashes. -/
theorem EngineBase.program_late
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length}
    (h : EngineBase p live I respond a m r f old fs ra (sig := []) (pk := pk) at_ flags ctx sc)
    (L : HashesLate p lib live I respond H a room m r f old fs outs e fee most dear bulk method
      answer)
    (cached : ∀ heap, room ≤ H.room heap → writerAssert.Cached p H heap)
    (found : witnessProgram? pk = some (ver, program)) (active : flags.witness = true)
    (present : r 0 ≠ 0) :
    ∃ vm pair main alt, OpensLate false p lib live I respond H a room old fs vm pair main alt r f m
      at_.script (word ([] : List UInt8).length) at_.cap (nativeWords r ver program.length) outs
      most ctx.tx.body := by
  obtain ⟨clean, push, minimal, on, p2sh⟩ := h.bits
  obtain ⟨both, observed, code⟩ := h.witness active
  have apart (vm pair : Word) (t : State) (via : ViaPair p live respond old fs vm pair r f m t) :
      ClearAt true old vm 440 ∧ ClearAt true old pair 48 := by
    obtain ⟨u, one, -⟩ := id via
    exact ⟨h.engine vm u one, h.array vm pair t via⟩
  obtain ⟨vm, pair, main, alt, t, -, -, path, ready⟩ := program_ready h.setup at_ observed clean
    push minimal (on.trans active) (p2sh.trans both) (program_ordinary found) found h.top h.zero.1
    h.zero.2 h.objects apart h.free h.parser h.unlocking h.locking h.size h.stack h.allocations code
    present h.source
  exact ⟨vm, pair, main, alt, t, t, path, .inl rfl, ready.1.1, h.keeps_caller ready,
    h.returns_late L cached path (.inl rfl) ready (h.native_text found).2.1⟩

/-- For every witness program in the redeem script of a P2SH output, NewEngine returns an engine
with new hashes. -/
theorem EngineBase.nested_late
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sig.length}
    (h : EngineBase p live I respond a m r f old fs ra (pk := pk) at_ flags ctx sc)
    (L : HashesLate p lib live I respond H a room m r f old fs outs e fee most dear bulk method
      answer)
    (cached : ∀ heap, room ≤ H.room heap → writerAssert.Cached p H heap)
    (only : sig = pushEncoding redeem) (lock : isPayToScriptHash pk = true)
    (found : witnessProgram? redeem = some (ver, program))
    (wide : 7 ≤ redeem.length ∨ Execute.Blocks p) (active : flags.witness = true)
    (deep : RedeemStack p live respond m r f old fs) (more : PushCode p live m old)
    (answers : PushRuntime p live respond old fs r f m (at_.script + 1) redeem.length) :
    ∃ vm pair main alt c, OpensLate true p lib live I respond H a room old fs vm pair main alt r f m
      at_.script (word sig.length) at_.cap (nestedWords at_.script c ver program.length) outs
      most ctx.tx.body := by
  obtain ⟨clean, push, minimal, on, p2sh⟩ := h.bits
  obtain ⟨both, observed, code⟩ := h.witness active
  obtain ⟨-, shape, tokens, pushes⟩ := nested_shape found
  have last : (FinalData.last sig).data = redeem := by
    rw [only, FinalData.last, tokens]
    rfl
  have length := congrArg List.length (only.trans shape)
  rw [List.length_cons] at length
  obtain ⟨vm, pair, main, alt, s, w, c, -, ⟨-, -, nonnull⟩, path, pushed, ready⟩ :=
    nested_ready h.setup at_ observed clean push minimal (on.trans active) (p2sh.trans both) h.top
      h.zero.1 h.zero.2 h.objects h.engine h.array h.free deep h.parser h.scanner h.unlocking
      h.locking h.size lock h.short.1 (only ▸ pushes) (scriptHash_plain lock) (last.symm ▸ found)
      (by rw [last]; exact only.trans shape) (wide.imp_left (by omega)) h.stack h.allocations code
      more (last.symm ▸ answers) h.source
  exact ⟨vm, pair, main, alt, c, s, w, path, .inr pushed, ready.1.1, h.keeps_caller ready,
    h.returns_late L cached path (.inr pushed) ready nonnull⟩

end BtcLean.Impl.ISA.X86.NewEngine
