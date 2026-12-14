import BtcLean.Impl.ISA.X86.ExecutePushReady

/-!
  # Consecutive x86-64 Step calls on a script with data pushes

  The suffix supplied to the next Step starts after the previous
  token's entire encoding. The newly appended item and all earlier
  slots survive the ordinal and link stores.

  Checked claims:
  * A nonempty remaining suffix locates a valid next opcode in the
    original script.
  * A checked push at any depth below 1000 can continue to that
    opcode without changing the operation count.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old pair script len sigCap capacity main alt ra : Word}
  {respond : State → Option State}

variable {bp index : Word} {w : State} {d slots : Nat}

/-- The remaining bytes returned by the linked read are precisely
the suffix after the token's full encoded width. -/
theorem ReadOpcode.suffix
    (path : ReadOpcode p s sp vm data bytes pos cap token rest ordinal count u) :
    bytes.drop (pos + token.byteSize) = rest := by
  obtain ⟨_, _, _, _, _, _, _, _, result, _⟩ := path
  obtain ⟨lt, read⟩ := result.parsed
  have suffix := (Script.Token.read_consumes read).2.2.1
  rw [← List.drop_eq_getElem_cons lt, List.drop_drop] at suffix
  exact suffix.symm

/-- A nonempty complete suffix after the data push supplies the
next Step call at the exact advanced cursor and ordinal. The only
writes update the engine ordinal and the Step return address. All the
stack headers through the one just appended survive the call.
The flags, P2SH marker and witness field are preserved as well. -/
theorem PushedSlice.nextStepFramed
    (done : PushedSlice p s (child old) vm main data bytes pos cap d 1003 token ordinal count u t)
    (path : ReadOpcode p s (child old) vm data bytes pos cap token rest ordinal count u)
    (access : StepAccess p (child old) vm (s.regs 14) data bytes)
    (space : PushSpace p (child old) vm main data bytes.length d 1003)
    (engine : Allocated p live old vm 440) (free : StackClear live old)
    (images : Images p live old m)
    (saved : SavedCalls t.mem (child old) vm bp ra) (err : readLE t.mem (vm + 256) 8 = 0)
    (kept : Preserved live old 296 m t.mem) (initial : PushContext s.mem vm index)
    (depth : d + 1 ≤ 1000) (bound : bytes.length ≤ 10000)
    (valid : Spend.Parses rest) (more : rest ≠ []) :
    CheckedArrives p t (fun w =>
      w.mem = repeatCall t.mem (child old) vm ordinal ∧
      PushControl vm t.mem w.mem ∧
      PushReady live m old s.fsBase vm main bp ra (s.regs 14) data index bytes
        (pos + token.byteSize) cap (d + 1) (ordinal + 1) count w ∧
      ∀ off n : Nat, off + n ≤ 24 * (d + 1) →
        readLE w.mem (main + word off) n = readLE t.mem (main + word off) n) := by
  have context := done.context path space access.apart initial
  have lt : pos + token.byteSize < bytes.length := by
    have ne := List.length_pos_of_ne_nil more
    rw [← path.suffix, List.length_drop] at ne
    omega
  obtain ⟨pc, w, trace, entry⟩ := done.again access space.write saved
    (images.method.after kept).1 (images.loop.after kept).1 images.loop.2.1
    context.2.2.2.1 depth lt bound
  obtain ⟨control, ready⟩ :=
    entry.readyWith done access space engine free saved err kept context lt
      (path.suffix.symm ▸ valid)
  refine ⟨pc, w, trace, entry.2.2.2.2.2.2.2.2, control, ready, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, mem⟩ := entry
  intro off n fits
  rw [mem, repeatCall]
  exact (((space.frame.flip.field off n (by omega)).storeField 376 8 (by decide)).read_store
    _ _).trans (((space.away.flip.field off n (by omega)).storeField 160 8
      (by decide)).read_store _ _)

/-- A nonempty complete suffix after the data push supplies the
next Step call at the exact advanced cursor and ordinal. All the
stack headers through the one just appended survive the call.
The flags, P2SH marker and witness field are preserved as well. -/
theorem PushedSlice.nextStepWith
    (done : PushedSlice p s (child old) vm main data bytes pos cap d 1003 token ordinal count u t)
    (path : ReadOpcode p s (child old) vm data bytes pos cap token rest ordinal count u)
    (access : StepAccess p (child old) vm (s.regs 14) data bytes)
    (space : PushSpace p (child old) vm main data bytes.length d 1003)
    (engine : Allocated p live old vm 440) (free : StackClear live old)
    (images : Images p live old m)
    (saved : SavedCalls t.mem (child old) vm bp ra) (err : readLE t.mem (vm + 256) 8 = 0)
    (kept : Preserved live old 296 m t.mem) (initial : PushContext s.mem vm index)
    (depth : d + 1 ≤ 1000) (bound : bytes.length ≤ 10000)
    (valid : Spend.Parses rest) (more : rest ≠ []) :
    CheckedArrives p t (fun w =>
      PushControl vm t.mem w.mem ∧
      PushReady live m old s.fsBase vm main bp ra (s.regs 14) data index bytes
        (pos + token.byteSize) cap (d + 1) (ordinal + 1) count w ∧
      ∀ off n : Nat, off + n ≤ 24 * (d + 1) →
        readLE w.mem (main + word off) n = readLE t.mem (main + word off) n) := by
  obtain ⟨pc, w, trace, _, post⟩ :=
    done.nextStepFramed path access space engine free images saved err kept initial depth bound
      valid more
  exact ⟨pc, w, trace, post⟩

/-- A nonempty complete suffix after the data push supplies the
next Step call at the exact advanced cursor and ordinal. All the
stack headers through the one just appended survive the call. -/
theorem PushedSlice.nextStep
    (done : PushedSlice p s (child old) vm main data bytes pos cap d 1003 token ordinal count u t)
    (path : ReadOpcode p s (child old) vm data bytes pos cap token rest ordinal count u)
    (access : StepAccess p (child old) vm (s.regs 14) data bytes)
    (space : PushSpace p (child old) vm main data bytes.length d 1003)
    (engine : Allocated p live old vm 440) (free : StackClear live old)
    (images : Images p live old m)
    (saved : SavedCalls t.mem (child old) vm bp ra) (err : readLE t.mem (vm + 256) 8 = 0)
    (kept : Preserved live old 296 m t.mem) (initial : PushContext s.mem vm index)
    (depth : d + 1 ≤ 1000) (bound : bytes.length ≤ 10000)
    (valid : Spend.Parses rest) (more : rest ≠ []) :
    CheckedArrives p t (fun w =>
      PushReady live m old s.fsBase vm main bp ra (s.regs 14) data index bytes
        (pos + token.byteSize) cap (d + 1) (ordinal + 1) count w ∧
      ∀ off n : Nat, off + n ≤ 24 * (d + 1) →
        readLE w.mem (main + word off) n = readLE t.mem (main + word off) n) := by
  obtain ⟨pc, w, run, _, ready⟩ :=
    done.nextStepWith path access space engine free images saved err kept initial depth bound
      valid more
  exact ⟨pc, w, run, ready⟩

end BtcLean.Impl.ISA.X86.Execute
