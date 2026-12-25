import BtcLean.Impl.ISA.X86.ExecuteReadInitial
import BtcLean.Impl.ISA.X86.ExecuteSaved

/-!
  # The first complete token from x86-64 Execute

  Execute enters the ordinary loop on the returned engine. Step reads
  a token of any width from the selected slice. The new link for
  executeOpcode replaces Next's link, below all the saved caller words.

  Checked claims:
  * The linked Execute entry reaches executeOpcode with the original
    receiver, the selected opcode record and the entire payload.
  * The tokenizer has consumed precisely the first token. The opcode
    index and operation count are still zero.
  * The saved caller slots, nil error and protected memory survive.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead Apart)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Execute (scriptCount_first)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t : State}

open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old pair script len sigCap capacity main alt ra : Word}
  {respond : State → Option State} {f : Flags}

/-- The call to executeOpcode retains the saved caller state and
the tokenizer's original error data word. -/
theorem ReadOpcode.savedAfter {bp ordinal count : Word}
    (path : ReadOpcode p s sp vm data bytes pos cap token rest ordinal count t)
    (initial : SavedCalls (stepStores s.mem sp vm) sp vm bp ra)
    (apart : DisjointRead sp 440 vm 440) :
    SavedCalls t.mem sp vm bp ra ∧ readLE t.mem (vm + 256) 8 = readLE s.mem (vm + 256) 8 := by
  obtain ⟨_, _, _, _, _, _, _, _, published, _, call, _⟩ := path
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, pushed⟩ := call
  rw [pushed]
  refine ⟨?_, (((apart.storeField 120 8 (by decide)).field 256 8 (by decide)).read_store
    _ _).trans published.error⟩
  apply initial.keep
  intro off fits
  have gap : Apart (sp + 120) (sp + 368) 72 := DisjointRead.atOffsets _ (by decide)
  refine ((gap.field off 8 fits).read_store _ _).trans ?_
  have eq := published.frame.upper apart (8 + off) (by omega)
  have addr : sp + 360 + word (8 + off) = sp + 368 + BitVec.ofNat 64 off := by
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc sp 360]
    rfl
  rw [addr] at eq
  exact eq

/-- The first call to executeOpcode retains the saved caller state and
the tokenizer's original error data word. -/
theorem ReadOpcode.saved {bp ordinal count : Word}
    (path : ReadOpcode p s sp vm data bytes pos cap token rest ordinal count t)
    (mem : s.mem = saved (incoming m sp ra) sp vm bp)
    (apart : DisjointRead sp 440 vm 440) :
    SavedCalls t.mem sp vm bp ra ∧ readLE t.mem (vm + 256) 8 = readLE s.mem (vm + 256) 8 := by
  have initial : SavedCalls (stepStores s.mem sp vm) sp vm bp ra := by
    rw [mem]
    obtain ⟨a, b, c, d, e, f, g, i, _⟩ := step_slots m sp vm bp ra
    exact ⟨a, b, c, d, e, f, g, i⟩
  exact path.savedAfter initial apart

/-- The first Step call consumes the first token of the selected
script, retaining the caller's saved state and live inputs before
dispatching the opcode. -/
def FirstRead (p : Permissions) (live : Word → Prop) (m : Memory)
    (old fs vm bp ra g data : Word) (bytes : List UInt8) (cap : Nat)
    (token : Script.Token) (rest : List UInt8) (s u : State) : Prop :=
  ∃ t, CheckedTrace p (invoke s ra) t ∧
    AtStep (incoming s.mem (child old) ra) (child old) fs vm bp g t ∧
    ReadOpcode p t (child old) vm data bytes 0 cap token rest 0 0 u ∧
    SavedCalls u.mem (child old) vm bp ra ∧ readLE u.mem (vm + 256) 8 = 0 ∧
    Preserved live old 296 m u.mem

/-- On a returned engine, the linked Execute, loop and Step calls
reach executeOpcode with the first complete token and its exact data
slice. The selected script may begin with any successful push. -/
theorem readFirst (ret : Returned p live respond old fs vm pair main alt r f m script len sigCap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) data capacity bytes)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (ptr : (if len = 0 then r 0 else script) = data)
    (size : (if len = 0 then r 3 else len) = word bytes.length)
    (space : (if len = 0 then r 1 else sigCap) = capacity)
    (nonempty : 0 < bytes.length) (bound : bytes.length ≤ 10000) (ra : Word) :
    ∃ token rest, Script.Token.read bytes[0] (bytes.drop 1) = some (token, rest) ∧
      Spend.Parses rest ∧ CheckedArrives p (invoke s ra)
        (FirstRead p live m old fs vm (r 5) ra (r 14) data bytes capacity.toNat token rest s) := by
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, h⟩ := ret
  have obj := returnedFrame h
  have access := StepAccess.ofParseInput env images image ctx obj.engine free clear
  obtain ⟨initial, ⟨pc, rs, flags, out, tls⟩, run, entry⟩ :=
    toStepWith h env image ctx.access.toReadable images.wrapper images.loop free clear stack ra
  have original := entry
  obtain ⟨addr, top, bp, engine, thread, seg, lo, hi, mem⟩ := entry
  dsimp only at addr top bp engine thread seg lo hi mem
  subst pc out tls
  have frame := beforeStep_framed s.mem (child old) vm (r 5) ra
  have keep : Preserved live old 296 m (saved (incoming s.mem (child old) ra) (child old) vm
      (r 5)) := fun a n alive away =>
    (frame _ _ (separate (free a n alive away))).trans (obj.kept a n alive away)
  obtain ⟨scripts, index, _⟩ := h.headers
  have two : readLE s.mem (vm + 136) 8 = 2 := by
    simpa [BitVec.add_assoc] using scripts.2.1
  have idx := (frame _ _ (access.apart.field 152 8 (by decide))).trans index
  have count := (frame _ _ (access.apart.field 136 8 (by decide))).trans two
  have valid : (if len = 0 then (1 : Word) else 0) = 0 ∨
      (if len = 0 then (1 : Word) else 0) = 1 := by split <;> simp
  obtain ⟨input, prev, nil⟩ := firstInput h env image ctx access ptr size space ra
  obtain ⟨opcode, ops⟩ := initialCounters h
  have op := (frame _ _ (access.apart.field 160 8 (by decide))).trans opcode
  have charged := (frame _ _ (access.apart.field 376 8 (by decide))).trans ops
  rw [← thread] at access
  obtain ⟨token, rest, u, parsed, tail, path⟩ :=
    readOpcode (fs := fs) (f := flags) access (images.method.after keep).1 (image.next.after keep).1
      top bp engine lo hi (by rw [thread, keep _ _ image.guard image.apart]; exact image.room)
      idx (count.trans (scriptCount_first valid).symm) (.first valid) input nonempty (by omega)
        ctx.fits ctx.limit (by simpa using ctx.valid)
      op prev charged
  obtain ⟨calls, err⟩ := path.saved (m := s.mem) (ra := ra) (bp := r 5) rfl access.apart
  refine ⟨token, rest, parsed, tail, initial, u, run.trans path.trace, _, run, original, path,
    calls, err.trans nil, ?_⟩
  intro a n alive away
  exact (path.kept (separate (free a n alive away))
    ((obj.engine.apart alive).storeField 176 88 (by decide))).trans (keep a n alive away)

end BtcLean.Impl.ISA.X86.Execute
