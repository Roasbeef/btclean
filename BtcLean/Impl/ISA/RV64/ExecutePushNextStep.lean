import BtcLean.Impl.ISA.RV64.ExecutePushIteration

/-!
  # The next RV64 Step after a data push

  A nonempty remainder forces the checked false-and-nil return
  to the execution loop. The loop then calls Step again on the
  same script and the preserved stack.

  Checked claims:
  * The repeated call preserves all words of all occupied slots.
  * From the linked Execute entry, a first push with a suffix
    reaches the next Step with the original first item, opcode
    index one, zero charged operations and the full token cursor.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}

/-- The next Step starts with exactly the opcode index updated. -/
theorem PushAfter.resumeEffect
    (h : PushAfter live m old vm main ra g data index bytes pos capacity.toNat d ordinal count t)
    (ctx : ParseInput p live m old g data capacity bytes)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old g)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (separate : DisjointRead vm 440 main (24 * 1003))
    (size : bytes.length ≤ 10000) (inside : pos < bytes.length) (bound : d ≤ 1000) :
    CheckedArrives p t (fun u =>
      PushReady live m old vm main ra g data index bytes pos capacity.toNat d
        (ordinal + 1) count u ∧
      PriorSlots main d t.mem u.mem ∧ PushControl vm t.mem u.mem ∧
      u.mem = storeLE 8 t.mem (vm + 160) (word (ordinal + 1))) := by
  obtain ⟨_, _, path, _, last, _, _, _, _, _, _, stored, u, run, mem, ready⟩ :=
    h.nextStep ctx env images image engine clear size inside bound
  refine ⟨u, (path.tail last).trans run, ready, ?_⟩
  rw [mem, stored]
  exact ⟨priorSlots_index separate (by omega) _ _, PushControl.ordinalStore .., rfl⟩

/-- A nonterminal data push leads to the next call to Step, with
every earlier stack slot and script control field intact. -/
theorem PushAfter.resumeControl
    (h : PushAfter live m old vm main ra g data index bytes pos capacity.toNat d ordinal count t)
    (ctx : ParseInput p live m old g data capacity bytes)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old g)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (separate : DisjointRead vm 440 main (24 * 1003))
    (size : bytes.length ≤ 10000) (inside : pos < bytes.length) (bound : d ≤ 1000) :
    CheckedArrives p t (fun u =>
      PushReady live m old vm main ra g data index bytes pos capacity.toNat d
        (ordinal + 1) count u ∧
      PriorSlots main d t.mem u.mem ∧ PushControl vm t.mem u.mem) := by
  obtain ⟨u, run, ready, slots, control, _⟩ :=
    h.resumeEffect ctx env images image engine clear separate size inside bound
  exact ⟨u, run, ready, slots, control⟩

/-- A nonterminal data push leads to the next call to Step, with
every earlier stack slot intact across the checked return. -/
theorem PushAfter.resumeLoop
    (h : PushAfter live m old vm main ra g data index bytes pos capacity.toNat d ordinal count t)
    (ctx : ParseInput p live m old g data capacity bytes)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old g)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (separate : DisjointRead vm 440 main (24 * 1003))
    (size : bytes.length ≤ 10000) (inside : pos < bytes.length) (bound : d ≤ 1000) :
    CheckedArrives p t (fun u =>
      PushReady live m old vm main ra g data index bytes pos capacity.toNat d
        (ordinal + 1) count u ∧
      PriorSlots main d t.mem u.mem) := by
  obtain ⟨u, trace, ready, prev, _⟩ :=
    h.resumeControl ctx env images image engine clear separate size inside bound
  exact ⟨u, trace, ready, prev⟩

/-- If the first data push leaves a nonempty suffix, the linked
Execute entry reaches Step again. This holds for either script
chosen by the constructor and any complete trailing tokens. -/
theorem FirstPush.nextStep
    (req : FirstPush p live m old vm main ra (r 27) data bytes capacity.toNat token rest s t)
    (success : Success p live old vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) data capacity bytes)
    (clear : Clear old vm 440) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (nonempty : 0 < bytes.length) (size : bytes.length ≤ 10000)
    (parsed : Script.Token.read bytes[0] (bytes.drop 1) = some (token, rest)) (more : rest ≠ []) :
    rest = bytes.drop token.byteSize ∧ Spend.Parses rest ∧ token.byteSize < bytes.length ∧
    CheckedArrives p (invoke s ra) (fun u =>
      PushReady live m old vm main ra (r 27) data (if len = 0 then 1 else 0) bytes token.byteSize
        capacity.toNat 1 1 0 u ∧
      PushItem p live m old main data 0 0 capacity.toNat token u.mem) := by
  obtain ⟨suffix, whole, w, first, done, slot⟩ :=
    req.after success env image ctx clear free frame array nonempty parsed
  have inside : token.byteSize < bytes.length := by
    have := List.length_pos_of_ne_nil more
    rw [suffix, List.length_drop] at this
    omega
  have h := pushStackOfReturn (.of success) env ctx free clear frame array
  obtain ⟨u, path, ready, prev⟩ :=
    done.resumeLoop ctx env images image (returnedFrame success).engine clear h.away size
      inside (by decide)
  exact ⟨suffix, whole, inside, u, first.trans path, ready,
    slot.keep prev (by decide) ready.kept⟩

end BtcLean.Impl.ISA.RV64.Execute
