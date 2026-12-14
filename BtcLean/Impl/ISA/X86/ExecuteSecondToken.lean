import BtcLean.Impl.ISA.X86.ExecuteTokenAt

/-!
  # The second x86-64 token after OP_0

  The repeated Step consumes the next byte of the same locking
  script. This is a return from the tokenizer to Step.

  Checked claims:
  * A bounded width-one locking script starting with OP_0 reaches
    the second successful Next return when a second byte is present.
  * The current byte agrees with Token.read and the cursor advances
    to two. The first item remains the nil slice from OP_0.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead Apart)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64.Execute (Plain)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp fs vm pair script cap main alt bp ra buf len capacity index : Word}
  {pos : Nat} {s t : State} {f : Flags} {respond : State → Option State} {pk : List UInt8}

/-- The memory at the second Next entry contains the nil element,
the incremented opcode index and the repeated call's links. -/
def secondEntry (m : Memory) (sp vm main bp ra : Word) : Memory :=
  stepStores (repeatCall (afterZero m sp vm main bp ra) sp vm 0) sp vm

/-- Public Execute on the returned engine reaches the second
successful Next return. The tokenizer cursor is two and its
ordinal is one. The first nil stack element remains in place. -/
theorem secondAfterZero (ret : Returned p live respond old fs vm pair main alt r f m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk)
    (code : DispatchImages p live old m)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (item : DisjointRead main 24 (child old) 440)
    (size : r 3 = word pk.length) (more : 1 < pk.length) (limit : pk.length ≤ 10000)
    (zero : pk[0]'(by omega) = 0) (ra : Word) :
    CheckedArrives p (invoke s ra) (fun t =>
      TokenAt (secondEntry s.mem (child old) vm main (r 5) ra) (child old) fs vm (r 14)
        (r 0) pk 1 pk[1] t ∧
      StepData live m old vm main (r 5) ra 0 0 0 1 t.mem ∧
      (readLE t.mem (vm + 208) 4).truncate 32 = 1 ∧ readLE t.mem (vm + 160) 8 = 1 ∧
      readLE t.mem (child old + 360) 8 = vm + 176) := by
  obtain ⟨initial, t, path, req, data, view, _, ord, nil, idx, ptr, _⟩ :=
    repeatAfterZero ret env images ctx code stack free apart item size more limit zero ra
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨_, u, run, _, last, token⟩ :=
    req.readToken success env ctx free clear data.2.2.2.2 view nil more limit
  obtain ⟨_, _, _, _, _, _, _, _, before⟩ := req
  refine ⟨initial, u, path.trans (run.tail last), ?_, ?_⟩
  · rw [before] at token
    exact token
  obtain ⟨_, _, _, _, _, _, _, _, out, _, _, _, ordinal, _⟩ := token
  have advanced : (readLE u.mem (vm + 208) 4).truncate 32 = 1 := by
    simp only [BitVec.add_assoc] at ordinal
    exact ordinal.trans ((congrArg (· + 1) ord).trans rfl)
  refine ⟨?_, advanced, ?_, ?_⟩ <;> rw [out]
  · exact data.token free clear item (itemEngine success)
      (fun _ _ alive => (returnedFrame success).engine.apart alive) _ _
  · exact (tokenStores_read (((separate clear).storeField 112 8 (by decide)).field 160 8
      (by decide)) (DisjointRead.atOffsets _ (by decide)) _ _ _).trans idx
  exact (tokenStores_read (DisjointRead.atOffsets _ (by decide))
    (((separate clear).flip.storeField 176 88 (by decide)).field 360 8 (by decide))
    _ _ _).trans ptr

end BtcLean.Impl.ISA.X86.Execute
