import SailTrace
import BtcLean.Impl.ISA.RV64.NextFailureAccess

/-!
  # Paired RV64 execution around Go error responses

  A failed push calls concatstring4 and convT. The caller and both
  linker trampolines execute in Sail. The two runtime responses are
  ordinary external contracts and remain explicit in the result.

  Checked claims:
  * At every reached helper call, the existing runtime contract
    supplies the preservation of the live bytes needed for execution
    to resume in the original images.
  * A failed push returns false in Sail and publishes the boxed error
    for its actual opcode and independent failure reason.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {start s t : State}
  {images : Word → Array (BitVec 8) → Prop} {respond : State → Option State}
  {protect readable : Word → Prop} {sp g data : Word} {why : PushFailure}

/-- Every fetchable image lies in the region kept by runtime calls. -/
def Protected (protect : Word → Prop) (images : Word → Array (BitVec 8) → Prop) : Prop :=
  ∀ base code, images base code → Span protect base code.size

private theorem Loaded.resume (loaded : Loaded p images s.mem)
    (stable : Protected protect images) (keep : Keeps protect s.mem t.mem) :
    Loaded p images t.mem := by
  intro base code mem
  obtain ⟨ex, mapped, cert⟩ := loaded base code mem
  exact ⟨ex, keep.mapped (stable base code mem) mapped, cert⟩

-- ViaError records the two exact responses, but forgets their frame
-- conditions. Restrict the response graph to frame-preserving edges
-- before applying the checked theorem. Its required calls all remain.
/-- Restrict the helper graph to responses preserving every protected byte. -/
noncomputable def preserving (protect : Word → Prop) (respond : State → Option State)
    (s : State) : Option State := by
  classical
  exact (respond s).filter (fun t => decide (Keeps protect s.mem t.mem))

private theorem preserving_iff :
    preserving protect respond s = some t ↔ respond s = some t ∧ Keeps protect s.mem t.mem := by
  simp [preserving]

/-- The restricted relation satisfies the same two runtime contracts,
because each required response already preserves all protected bytes. -/
theorem preserving_runtime
    (runtime : Next.ErrorRuntime respond protect readable start sp g) :
    Next.ErrorRuntime (preserving protect respond) protect readable start sp g := by
  intro cur path stack thread reason
  have original : Through step (Next.ErrorCall respond) start cur :=
    Through.weaken path (fun _ _ h => ⟨h.1, (preserving_iff.mp h.2).1⟩)
  obtain ⟨concat, box⟩ := runtime cur original stack thread reason
  constructor
  · intro call link mapped zero input
    obtain ⟨out, reply, resumed, made⟩ := concat call link mapped zero input
    exact ⟨out, preserving_iff.mpr ⟨reply, resumed.2.2.2⟩, resumed, made⟩
  · intro call link mapped kind addr access ptr len data value
    obtain ⟨out, reply, resumed, made⟩ :=
      box call link mapped kind addr access ptr len data value
    exact ⟨out, preserving_iff.mpr ⟨reply, resumed.2.2.2⟩, resumed, made⟩

/-- The same two mapped Go entries and their actual responses delimit
a paired trace from the string continuation to the boxing routine. -/
def PairedError (p : Permissions) (images : Word → Array (BitVec 8) → Prop)
    (protect : Word → Prop) (respond : State → Option State) (why : PushFailure)
    (s t : State) : Prop :=
  ∃ a b, s.pc = btcdRV64ConcatString4Base ∧
    Mapped btcdRV64ConcatString4Base btcdRV64ConcatString4 s.mem ∧
    respond s = some a ∧ Keeps protect s.mem a.mem ∧ a.pc = Next.afterConcat why ∧
    Relation.ReflTransGen (PairedIn p images) a b ∧
    b.pc = btcdRV64ConvTBase ∧ Mapped btcdRV64ConvTBase btcdRV64ConvT b.mem ∧
    b.regs 1 = Next.afterBox why ∧ b.regs 10 = errorType btcdRV64ErrorITab ∧
    b.regs 11 = s.regs 2 + 80 ∧ ErrorValueAt b.mem (b.regs 11) (a.regs 10) (a.regs 11) ∧
    respond b = some t ∧ Keeps protect b.mem t.mem

/-- The instructions between the two external responses retire in Sail,
and the original images remain available after boxing. -/
theorem paired_error (ramOK : UserRAM p) (gap : Gapped images)
    (loaded : Loaded p images s.mem) (stable : Protected protect images)
    (calls : Next.ViaError (withinImages p images) (preserving protect respond) why s t) :
    PairedError p images protect respond why s t ∧ Loaded p images t.mem := by
  obtain ⟨a, b, call, string, first, link, path, dest, box, back, kind, ptr, value, last⟩ := calls
  obtain ⟨reply, keep⟩ := preserving_iff.mp first
  obtain ⟨final, saved⟩ := preserving_iff.mp last
  have next := loaded.resume stable keep
  have run := paired_segment ramOK gap next path (by rw [dest]; decide)
  exact ⟨⟨a, b, call, string, reply, keep, link, run, dest, box, back, kind, ptr, value,
    final, saved⟩, (next.after path).resume stable saved⟩

/-- The caller and both trampolines contain all instructions executed
by Next outside the two external runtime responses. -/
def ErrorImages (addr : Word) (code : Array (BitVec 8)) : Prop :=
  (addr = btcdRV64NextBase ∧ code = btcdRV64Next) ∨
    (addr = btcdRV64ConcatString4TrampolineBase ∧ code = btcdRV64ConcatString4Trampoline) ∨
    (addr = btcdRV64ConvTTrampolineBase ∧ code = btcdRV64ConvTTrampoline)

private theorem next_fetches : everyHalfword btcdRV64Next 0
    (btcdRV64Next.size / 2) = true := by decide +kernel

private theorem concat_fetches : everyHalfword btcdRV64ConcatString4Trampoline 0 4 = true := by
  decide +kernel

private theorem box_fetches : everyHalfword btcdRV64ConvTTrampoline 0 4 = true := by
  decide +kernel

/-- At least one byte separates each pair of error-path images. -/
theorem error_gap : Gapped ErrorImages := by
  rintro a left b right (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  all_goals first | exact .inl ⟨rfl, rfl⟩ | exact .inr (by decide +kernel)

/-- The tokenizer's layout and error permissions give executable,
protected and Sail-certified images for all three native segments. -/
theorem error_loaded {tok : Word} {op : UInt8}
    (ex : TextAccess p btcdRV64NextBase btcdRV64Next.size)
    (access : Next.ErrorAccess p sp op) (layout : Next.ErrorLayout protect p.readable m sp tok) :
    Loaded p ErrorImages m ∧ Protected protect ErrorImages := by
  constructor
  · rintro a code (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨ex, layout.code.1, _, next_fetches⟩
    · exact ⟨access.toString, layout.toString.1, _, concat_fetches⟩
    · exact ⟨access.toBox, layout.toBox.1, _, box_fetches⟩
  · rintro a code (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact layout.code.2.1
    · exact layout.toString.2.1
    · exact layout.toBox.2.1

/-- Each trampoline retains its execute permission when the image
family includes the tokenizer and both error trampolines. -/
theorem narrowerError {op : UInt8}
    (member : ∀ a code, ErrorImages a code → images a code)
    (h : Next.ErrorAccess p sp op) : Next.ErrorAccess (withinImages p images) sp op :=
  ⟨h.name, h.len, h.write, h.spill,
    member_access (member _ _ (.inr (.inl ⟨rfl, rfl⟩))) h.toString,
    member_access (member _ _ (.inr (.inr ⟨rfl, rfl⟩))) h.toBox⟩

/-- On a failed independent Token.read, Next returns false and publishes
a boxed error after exactly two Go responses. Every caller instruction
including both linker stubs and the final return retires in Sail. -/
theorem paired_failed_read {bytes : List UInt8} {pos cap : Nat} {lt : pos < bytes.length}
    (ramOK : UserRAM p) (h : Next.PushAccess p r m data bytes pos cap lt)
    (access : Next.ErrorAccess p (r 2) bytes[pos])
    (layout : Next.ErrorLayout protect p.readable m (r 2) (r 10))
    (runtime : Next.ErrorRuntime respond protect p.readable ⟨btcdRV64NextBase, r, m⟩
      (Next.frame (r 2)) (r 27))
    (bad : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = none) :
    ∃ why s cur heap, FailedAt m data bytes[pos] pos bytes.length why ∧
      Relation.ReflTransGen (PairedIn p ErrorImages) ⟨btcdRV64NextBase, r, m⟩ s ∧
      Next.ConcatArgs s.mem (Next.frame (r 2)) (r 27) bytes[pos] why s.regs ∧
      PairedError p ErrorImages protect respond why s ⟨Next.afterBox why, cur, heap⟩ ∧
      PairedReturnIn p ErrorImages ⟨Next.afterBox why, cur, heap⟩ (fun t =>
        t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧
        (Next.writes (r 2) (r 10)).Preserves protect m t.mem ∧
        Rejected protect p.readable m t.mem (r 10) btcdRV64ErrorITabBase
          (message s.mem (Next.strings s.regs))) := by
  have e := h.entry
  have entry : Next.EntryAccess (withinImages p ErrorImages) r :=
    ⟨member_access (.inl ⟨rfl, rfl⟩) e.text, e.guard, e.spill, e.link, e.read, e.aligned⟩
  have narrow : Next.PushAccess (withinImages p ErrorImages) r m data bytes pos cap lt :=
    ⟨h.bound, h.fits, h.limit, entry, h.lookup, h.write, h.save, h.barrier, h.mapped,
      h.stack, h.aligned, h.input, h.link, h.spill, h.safe, h.flag, h.code, h.text⟩
  obtain ⟨loaded, stable⟩ := error_loaded e.text access layout
  obtain ⟨reason, call, cur, heap, failed, path, args, calls, ret⟩ :=
    Next.checked_failed_read narrow (narrowerError (fun _ _ mem => mem) access) layout
      (preserving_runtime runtime) bad
  have pc : call.pc = btcdRV64ConcatString4Base := by
    obtain ⟨_, _, pc, _⟩ := calls
    exact pc
  have run := paired_segment ramOK error_gap loaded path (by rw [pc]; decide)
  obtain ⟨pair, mapped⟩ := paired_error ramOK error_gap (loaded.after path) stable calls
  exact ⟨reason, call, cur, heap, failed, run, args, pair, paired_end ramOK error_gap mapped ret⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.preserving_runtime
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_error
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_failed_read

end BtcLean.Impl.ISA.RV64.SailCheck
