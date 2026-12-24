import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceRuntime

/-!
  # The first RV64 insertion establishes the sequence invariant

  Checked claims:
  * The checked singleton growth and depth check preserve the first payload.
  * The first cursor branch is valid with or without a suffix.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems withRegion Contents Owned)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap count n k j : Nat}
  {token : Script.Token} {op : UInt8} {program tail rest suffix bytes : List UInt8}
  {items : Items} {tokens : List Script.Token}

private theorem singletonStore
    (pos : 0 < bytes.length)
    (reader : Heap.Fresh live p.readable p.writable 0 0 buf bytes.length)
    (alloc : StackMove.Allocation (withBuffer live buf bytes.length) p array)
    (storage : Heap.Fresh (StackCopy.withHeader (withBuffer live buf bytes.length) array)
      p.readable p.writable 0 0 ptr bytes.length)
    (header : Output.Header heap a array (array + 24) (array + 24))
    (item : Output.Holds heap array ptr (ptr + word bytes.length) bytes) :
    Store p live heap a [(ptr, bytes)] array 1 buf bytes.length := by
  apply installed (by simp) (by simp) header _ reader
  refine ⟨?_, StackItems.Owned.appendWithArray (items := []) .nil pos ?_ ?_⟩
  · intro i hi
    have : i = 0 := by simpa using hi
    subst i
    simpa [word] using item
  · rw [StackItems.withItems_nil]
    exact alloc
  · rw [StackItems.withItems_nil]
    exact storage

/-- The first copy into an empty stack establishes the full loop
invariant, including the original reader, caller and header bounds. -/
theorem firstAdvance (setup : Setup p live m r bias fn sp guard canary data stop (op :: tail))
    (parse : Script.Token.read op tail = some (token, rest)) (pos : 0 < token.data.length)
    (first : Allocated p live response (bias + coreRV64EvalScriptBase) sp buf token.data.length
      ⟨bias + coreRV64EvalScriptBase, r, m⟩ s)
    (ready : Ready p live (bias + coreRV64EvalScriptBase) sp guard canary data stop
      buf token r m s)
    (refs : References s.mem sp) (policy : readLE s.mem (sp + 112) 8 = r 12 &&& 64)
    (calls : Insertion p live response (bias + coreRV64EvalScriptBase) fn sp buf array ptr
      token.data.length s t)
    (alloc : StackMove.Allocation (withBuffer live buf token.data.length) p array)
    (storage : Heap.Fresh (StackCopy.withHeader (withBuffer live buf token.data.length) array)
      p.readable p.writable 0 0 ptr token.data.length)
    (filled : StackCopy.Filled (withBuffer live buf token.data.length) s.regs
      (sp + -112) array ptr s.mem token.data t) :
    let base := bias + coreRV64EvalScriptBase
    ∃ u, CheckedTrace p t u ∧ u.pc = nextPC base rest ∧
      Current p live base sp guard canary stop r m [(ptr, token.data)] array 1 buf
        token.data.length (data + word token.byteSize) u := by
  obtain ⟨_, link, ⟨top, gp, tp, stack, obj, err⟩, dst, _, src, ver, index, _, last,
    depth, count, cursor, _, reader, vec, args, prior, saved, frame, exit, kept, mask,
    zero⟩ := ready
  obtain ⟨pc, regs, after⟩ := t
  obtain ⟨addr, restored, header, item, preserve⟩ := filled
  dsimp only at addr restored header item preserve
  rw [link] at addr
  subst pc
  rw [dst] at header preserve
  rw [src] at vec
  have copy := setup.copy
  have env := setup.env
  have keep : Eval.Copy.Kept live sp (r 10) s.mem after :=
    fun a n span => preserve a n (span.mono (fun _ h => .inl h))
  have slot := Eval.Copy.slot keep copy.reserved
  obtain ⟨_, st, g, th, _, stk, object, error, _, base', version, old, _, _, _, endReg⟩ := restored
  have cur := stk.trans stack
  have head : Output.Header after (regs 9) array (array + 24) (array + 24) := cur.symm ▸ header
  obtain ⟨inv, read⟩ := Eval.Copy.inverse copy args keep
  have images : Images p live m after := by
    intro a code image ex span
    unfold Allocated at first
    exact calls.mapped (first.mapped image ex span) ex span
  have same (off : Word) (lo : 336 ≤ off.toNat) (hi : off.toNat + 8 ≤ 1744) :
      readLE after (sp + off) 8 = readLE prior (sp + off) 8 :=
    (slot off hi).trans (kept.slot env.caller off hi (by omega) (by omega))
  have alt := (same 336 (by decide) (by decide)).trans exit.alt
  have endAlt := (same 344 (by decide) (by decide)).trans exit.last
  let base := bias + coreRV64EvalScriptBase
  have stable : Stable p live base sp guard canary r m after :=
    ⟨by simp (disch := decide) only [References, slot]; exact refs,
      (slot _ (by decide)).trans depth, (slot _ (by decide)).trans count,
      ⟨_, _, setup.prog.storage, by have := setup.small; omega, mask.after (slot _ (by decide))
        ⟨slot _ (by decide), slot _ (by decide), slot _ (by decide), slot _ (by decide)⟩⟩,
      (slot _ (by decide)).trans (policy.trans setup.off), alt, endAlt,
      copiedReads frame kept keep, canaryAfter copy exit.check kept keep, saved, exit.saved,
      fun off lo hi => (same off (by omega) hi).trans (exit.kept off lo hi)⟩
  have image := images setup.prog.ready.text exit.exec copy.reserved.image
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have mapped := region_mapped image 0 1408
  have fetch := region_span exit.exec.2 fits
  rw [BitVec.add_zero] at mapped fetch
  have spAt := st.trans top
  obtain ⟨⟨loc, rs, mem⟩, path, site, eq, active, held⟩ :=
    copyLimit (n := 1) (r := regs) mapped (spAt.symm ▸ exit.access)
      (spAt.symm ▸ exit.aligned) (cur.symm ▸ copy.copy.stackVec.2.1)
      (cur.symm ▸ copy.copy.stackVec.2.2.2.1) inv read head.1 head.2.1
      (spAt.symm ▸ alt) (spAt.symm ▸ endAlt) (by decide) ⟨exit.exec.1, fetch⟩
  dsimp only at eq active held
  subst mem
  have state : Registers r sp stop 0 rs := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, active, ?_⟩
    all_goals simp (disch := decide) only [held, spAt, g, th, cur, object, error,
      gp, tp, obj, err, version, ver, old, index, endReg, last]
    rfl
  obtain ⟨u, next, pc, result⟩ := advance setup site state (by decide)
      ((held 21 (by decide)).trans (base'.trans zero)) stable
    (singletonStore pos reader alloc storage header item) rfl
    (readerIntact copy env.child reader vec preserve).1 ((slot 208 (by decide)).trans cursor)
    (setup.source.drop parse) images
  exact ⟨u, path.trans next, pc, result⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
