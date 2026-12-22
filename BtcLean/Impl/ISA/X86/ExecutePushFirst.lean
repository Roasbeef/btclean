import BtcLean.Impl.ISA.X86.ExecutePushInitial

/-!
  # The first checked x86-64 data push from Execute entry

  The constructor selects the unlocking script if it is nonempty,
  otherwise the locking script. Its first token determines the slice
  pushed by the linked dispatcher. Step regains its caller state with
  the new cursor and a one-item main stack.

  Checked claims:
  * A leading OP_0 stores a nil slice in the first stack slot.
  * A direct or prefixed push of up to 520 bytes returns nil to Step
    on the actual engine returned by NewEngine.
  * The original protected memory, saved caller slots and second word
    of the nil tokenizer error survive the push.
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

/-- All saved links and protected reads survive a data push.
The tokenizer error's data word is still zero. -/
theorem PushedSlice.savedAt {outState : State} {d : Nat}
    (done : PushedSlice p t (child old) vm main data bytes pos cap d 1003 token ordinal count u s)
    (h : Success p live old fs vm pair m r script len sigCap main alt outState)
    (clear : Clear old vm 440) (outside : DisjointRead main (24 * 1003) (child old) 440)
    (free : StackClear live old) (room : d < 1003)
    (saved : SavedCalls u.mem (child old) vm (r 5) ra)
    (err : readLE u.mem (vm + 256) 8 = 0) (kept : Preserved live old 296 m u.mem) :
    SavedCalls s.mem (child old) vm (r 5) ra ∧ readLE s.mem (vm + 256) 8 = 0 ∧
      Preserved live old 296 m s.mem := by
  have engine := (returnedFrame h).engine
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, items, _, _⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, mem, _⟩ := done.back
  have same {a : Word} {n : Nat} (fr : DisjointRead (child old) 152 a n)
      (dep : DisjointRead (vm + 296) 8 a n)
      (it : DisjointRead (StackPush.slot main d) 24 a n) : readLE s.mem a n = readLE u.mem a n := by
    rw [mem]
    exact pushMemory_read (d := d) (main := main) fr dep it _ _ _ _
  have inside : 24 * d + 24 ≤ 24 * 1003 := by omega
  have gap := separate clear
  have low : DisjointRead (child old) 152 (child old + 368) 72 := by
    simpa using (show DisjointRead (child old + 0#64) 152 (child old + 368) 72 from
      DisjointRead.atOffsets _ (by decide))
  have frame := (gap.flip.storeField 296 8 (by decide)).field 368 72 (by decide)
  have stack := (outside.storeField (24 * d) 24 inside).field 368 72 (by decide)
  refine ⟨saved.keep ?_, ?_, ?_⟩
  · intro off fits
    exact same (low.field off 8 fits) (frame.field off 8 fits)
      (stack.field off 8 fits)
  · have away := items.apart (engine.protectedSpan.mono fun _ ha => Or.inl ha)
    exact (same
      (fun i hi => le_trans (by decide) ((gap.field 256 8 (by decide)) i hi))
      (DisjointRead.atOffsets _ (by decide))
      ((away.storeField (24 * d) 24 inside).field 256 8 (by decide))).trans err
  intro a n alive away
  have fr := separate (free _ _ alive away)
  have slot := items.apart (alive.mono fun _ ha => Or.inl (Or.inl ha))
  exact (same (fun i hi => le_trans (by decide) (fr i hi))
    ((engine.apart alive).storeField 296 8 (by decide))
    (slot.storeField (24 * d) 24 inside)).trans (kept a n alive away)

/-- All saved links and protected reads survive the first push.
The tokenizer error's data word is still zero. -/
theorem PushedSlice.saved {outState : State}
    (done : PushedSlice p t (child old) vm main data bytes 0 cap 0 1003 token 0 0 u s)
    (h : Success p live old fs vm pair m r script len sigCap main alt outState)
    (clear : Clear old vm 440) (outside : DisjointRead main (24 * 1003) (child old) 440)
    (free : StackClear live old)
    (saved : SavedCalls u.mem (child old) vm (r 5) ra)
    (err : readLE u.mem (vm + 256) 8 = 0) (kept : Preserved live old 296 m u.mem) :
    SavedCalls s.mem (child old) vm (r 5) ra ∧ readLE s.mem (vm + 256) 8 = 0 ∧
      Preserved live old 296 m s.mem := by
  exact done.savedAt h clear outside free (by decide) saved err kept

/-- Execute on the returned engine reaches Step with the exact
first item, checked return and saved caller state. -/
def FirstPush (p : Permissions) (live : Word → Prop) (m : Memory)
    (old fs vm main bp ra g data : Word) (bytes : List UInt8) (cap : Nat)
    (token : Script.Token) (rest : List UInt8) (s u : State) : Prop :=
  ∃ t, CheckedTrace p (invoke s ra) t ∧
    AtStep (incoming s.mem (child old) ra) (child old) fs vm bp g t ∧
    ReadOpcode p t (child old) vm data bytes 0 cap token rest 0 0 u ∧
    Returns p u (fun w =>
      PushedSlice p t (child old) vm main data bytes 0 cap 0 1003 token 0 0 u w ∧
      SavedCalls w.mem (child old) vm bp ra ∧ readLE w.mem (vm + 256) 8 = 0 ∧
      Preserved live old 296 m w.mem)

/-- The initial opcode installs the exact nil or nonempty
signature slice and returns to Step with the original caller intact. -/
theorem firstPushInitial
    (ret : Returned p live respond old fs vm pair main alt r f m script len sigCap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) data capacity bytes)
    (code : DispatchImages p live old m)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (ptr : (if len = 0 then r 0 else script) = data)
    (size : (if len = 0 then r 3 else len) = word bytes.length)
    (space : (if len = 0 then r 1 else sigCap) = capacity)
    (nonempty : 0 < bytes.length) (bound : bytes.length ≤ 10000) (ra : Word)
    (read : Script.Token.read bytes[0] (bytes.drop 1) = some (token, rest))
    (push : (1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78) ∨
      token = ⟨0, []⟩ ∧ EmptyHandler p)
    (limit : token.data.length ≤ 520) :
    Spend.Parses rest ∧ CheckedArrives p (invoke s ra)
      (FirstPush p live m old fs vm main (r 5) ra (r 14) data bytes capacity.toNat
        token rest s) := by
  obtain ⟨first, _, actual, tail, pc, u, trace, t, start, entry, path, saved, err, kept⟩ :=
    readFirst ret env images image ctx stack free apart ptr size space nonempty bound ra
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (actual.symm.trans read))
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, h⟩ := ret
  have room := PushSpace.ofReturned h env image ctx outside
  have access := StepAccess.ofParseInput env images image ctx (returnedFrame h).engine free clear
  obtain ⟨text, header, guard, fits, tap, depth, minimal⟩ :=
    entry.pushSetup h image code free clear
  have thread := entry.2.2.2.2.1
  rw [← thread] at access
  have done : Returns p u (PushedSlice p t (child old) vm main data bytes 0 capacity.toNat
      0 1003 first 0 0 u) := by
    rcases push with ordinary | zero
    · exact path.push access ctx.fits text room header guard fits tap depth minimal ordinary limit
    exact path.pushInitial access ctx.fits text room header guard fits tap depth minimal
      (.inr ⟨rfl, rfl, zero⟩) limit
  obtain ⟨before, w, run, decode, last, result⟩ := done
  exact ⟨tail, pc, u, trace, t, start, entry, path, before, w, run, decode, last, result,
    result.saved h clear outside free saved err kept⟩

/-- Execute consumes a first direct or prefixed push in either
selected script. The linked dispatcher appends its data to the
empty main stack and returns a nil error to Step. -/
theorem firstPush (ret : Returned p live respond old fs vm pair main alt r f m script len sigCap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) data capacity bytes)
    (code : DispatchImages p live old m)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (ptr : (if len = 0 then r 0 else script) = data)
    (size : (if len = 0 then r 3 else len) = word bytes.length)
    (space : (if len = 0 then r 1 else sigCap) = capacity)
    (nonempty : 0 < bytes.length) (bound : bytes.length ≤ 10000) (ra : Word)
    (read : Script.Token.read bytes[0] (bytes.drop 1) = some (token, rest))
    (push : 1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78)
    (limit : token.data.length ≤ 520) :
    Spend.Parses rest ∧ CheckedArrives p (invoke s ra)
      (FirstPush p live m old fs vm main (r 5) ra (r 14) data bytes capacity.toNat
        token rest s) := by
  exact firstPushInitial ret env images image ctx code stack free apart outside ptr size space
    nonempty bound ra read (.inl push) limit

end BtcLean.Impl.ISA.X86.Execute
