import BtcLean.Impl.ISA.RV64.ExecuteNopCheck

/-!
  # The RV64 back edge for repeated OP_NOPs

  When the updated cursor is still below the length, Step retains
  the nil or numeric item and the active script. The opcode index
  advances without disturbing the tokenizer or either saved receiver.

  Checked claims:
  * The engine fields and protected ranges survive the index write.
  * An interior cursor takes the linked return path and establishes
    the next NOP's preconditions.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView signed32)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair script cap main alt ra g : Word} {s t : State} {pk : List UInt8}
  {respond : State → Option State} {k n : Nat}

/-- Writing the next opcode index preserves the stack data, caller
slots, script selection and protected inputs. -/
theorem SingletonData.index {buf len capacity : Word}
    (data : SingletonData live m old vm main ra buf len capacity heap)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (apart : DisjointRead main 24 vm 440) (next : Word) :
    SingletonData live m old vm main ra buf len capacity
      (storeLE 8 heap (vm + 160) next) := by
  obtain ⟨calls, plain, head, elem, alt, depth, minimal, kept⟩ := data
  have stack (off : Word) (fits : off.toNat + 8 ≤ 296) :
      readLE (storeLE 8 heap (vm + 160) next) (base old + off) 8 =
        readLE heap (base old + off) 8 := by
    have sep := (separate clear).1.flip.storeField 160 8 (by decide)
    exact DisjointRead.read_store (by simpa using sep.field off.toNat 8 fits) _ _
  have first (off : Word) (fits : off.toNat + 8 ≤ 24) :
      readLE (storeLE 8 heap (vm + 160) next) (main + off) 8 = readLE heap (main + off) 8 := by
    have sep := apart.flip.storeField 160 8 (by decide)
    exact DisjointRead.read_store (by simpa using sep.field off.toNat 8 fits) _ _
  unfold SingletonData
  simp (disch := decide) only [SavedCalls, Plain, SliceAt, BitVec.add_assoc, stack, first,
    DisjointRead.read_field]
  refine ⟨calls, plain, ?_, elem, alt, depth, minimal,
    engine.preserved kept (Framed.write (by decide) (fun _ _ _ => rfl))⟩
  simpa only [SliceAt, BitVec.add_assoc] using head

/-- Updating the opcode index preserves the nil operand and the
caller and engine data in the OP_0 case. -/
theorem StepData.index (data : StepData live m old vm main ra heap)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (apart : DisjointRead main 24 vm 440) (next : Word) :
    StepData live m old vm main ra (storeLE 8 heap (vm + 160) next) := by
  exact SingletonData.index data engine clear apart next

/-- The bounded Go length and the signed cursor comparison use
the same script length as the current view. -/
theorem signedLength {ptr : Word} (view : ScriptView heap (vm + 176) ptr pk k)
    (limit : pk.length ≤ 10000) :
    signed32 (readLE heap (vm + 184) 8) = (pk.length : Int) := by
  have len : readLE heap (vm + 184) 8 = BitVec.ofNat 64 pk.length := by
    simpa [BitVec.add_assoc] using view.size
  rw [len, signed32, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide),
    ← BitVec.ofInt_natCast]
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

/-- When another script byte remains the checked Step branch
advances the opcode index to match the tokenizer cursor. The next
prologue sees the same length, bytes, ordinal and nil error. -/
theorem SingletonChecked.advance {buf len capacity : Word}
    (req : SingletonChecked live m old vm main ra buf len capacity (r 27) (r 10) pk k t)
    (updated : SingletonData live m old vm main ra buf len capacity
      (storeLE 8 t.mem (vm + 160) (word (k + 1))))
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (images : Images p live old m) (ctx : Parsing p live m old (r 27) (r 10) pk)
    (clear : Clear old vm 440) (free : StackClear live old)
    (limit : pk.length ≤ 10000) (more : k + 1 < pk.length) :
    ∃ u, CheckedTrace p t u ∧ u.mem = storeLE 8 t.mem (vm + 160) (word (k + 1)) ∧
      SingletonReady live m old vm main ra buf len capacity (r 27) (r 10) pk k u := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, top, thread, receiver, data, count, idx, view, ordinal, nil⟩ := req
  dsimp only at addr top thread receiver data count idx view ordinal nil updated
  subst pc
  have engine := (returnedFrame h).engine
  have method := images.method.after data.2.2.2.2.2.2.2
  have cursor : signed32 (readLE out (vm + 204) 4) = ↑(k + 1 : Nat) := by
    simpa [BitVec.add_assoc] using view.cursor
  obtain ⟨u, path, ret, sp, tg, mem⟩ := moreBytes method.1 method.2.1
    (engine.apart method.2.2.1) engine.1.2.1 engine.2.1 engine.2.2.1 receiver idx nil
    (by rw [cursor, signedLength view limit]; omega)
  rw [show word k + 1 = word (k + 1) from BitVec.ofNat_add_ofNat k 1] at mem
  let next := storeLE 8 out (vm + 160) (word (k + 1))
  have kept : Preserved live old 296 m (stepStores next (base old) vm) :=
    fun a n alive away => (stepStores_framed _ _ _ a n (separate (free a n alive away)).1).trans
      (updated.2.2.2.2.2.2.2 a n alive away)
  have field (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440)
      (index : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 160).toNat) :
      readLE (stepStores next (base old) vm) (vm + off) n = readLE out (vm + off) n :=
    (stepStores_framed _ _ _ _ _ (separate (clear.field fits)).1).trans
      ((DisjointRead.atOffsets vm index).read_store _ _)
  refine ⟨u, path, mem, ret, sp.trans top, tg.trans thread, ?_⟩
  rw [mem]
  refine ⟨updated, ?_, Scan.read_eight .., ⟨?_, ?_, ?_, ctx.afterBytes kept⟩, ?_, ?_⟩
  · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact count
  all_goals unfold next at field
  all_goals simp (disch := decide) only [BitVec.add_assoc, field]
  · exact view.basePtr
  · simpa only [BitVec.add_assoc] using view.size
  · exact cursor
  · exact ordinal
  exact nil

/-- In the nil case the interior cursor returns to the next NOP with
the operand still empty and the updated opcode index. -/
theorem NopChecked.advance
    (req : NopChecked live m old vm main ra (r 27) (r 10) pk k t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (images : Images p live old m) (ctx : Parsing p live m old (r 27) (r 10) pk)
    (clear : Clear old vm 440) (free : StackClear live old)
    (limit : pk.length ≤ 10000) (more : k + 1 < pk.length) :
    CheckedArrives p t (NopReady live m old vm main ra (r 27) (r 10) pk k) := by
  have updated := StepData.index req.2.2.2.2.1 (returnedFrame h).engine clear (itemEngine h)
    (word (k + 1))
  obtain ⟨u, run, _, ready⟩ :=
    SingletonChecked.advance req updated h images ctx clear free limit more
  exact ⟨u, run, ready⟩

end BtcLean.Impl.ISA.RV64.Execute
