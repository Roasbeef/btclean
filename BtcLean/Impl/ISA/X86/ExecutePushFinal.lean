import BtcLean.Impl.ISA.X86.ExecutePushFirst
import BtcLean.Impl.ISA.X86.ExecuteNopDrop

/-!
  # The last x86-64 data push and its stack checks

  A one-token script ends at its full byte length, while the opcode
  index advances from zero to one. The engine, caller and first stack
  slot survive independently of the width of the opcode's length field.

  Checked claims:
  * The plain second script has one item and no conditional or alternate
    stack entries on return from the first push.
  * Once all input bytes were consumed, Step checks the combined depth
    and reaches DropN with the opcode index set to one.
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

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt txCopy tokenizer tokenFields stackStores assigned)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old pair script len sigCap capacity main alt ra : Word}
  {respond : State → Option State}


open BtcLean.Impl.ISA.RV64.Execute (Plain)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

variable {w : State} {protect : Word → Prop}

/-- The first push on the second script retains its original engine
context, the saved caller and the appended slice. -/
theorem PushedSlice.finalData
    (done : PushedSlice p t (child old) vm main data bytes 0 cap 0 1003 token 0 0 u w)
    (entry : AtStep (incoming s.mem (child old) ra) (child old) fs vm (r 5) (r 14) t)
    (path : ReadOpcode p t (child old) vm data bytes 0 cap token rest 0 0 u)
    (h : Success p live old fs vm pair m r script 0 sigCap main alt s)
    (clear : Clear old vm 440)
    (saved : SavedCalls w.mem (child old) vm (r 5) ra)
    (kept : Preserved live old 296 m w.mem) :
    StepData live m old vm main (r 5) ra (sliceBase data 0 cap token.opcode)
      (word token.data.length) (sliceCapacity 0 cap token.opcode) 1 w.mem ∧
      readLE w.mem (vm + 360) 8 = 0 ∧ readLE w.mem (vm + 328) 8 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, init⟩ := entry
  obtain ⟨_, _, _, _, _, _, _, _, _, mem, header, slice⟩ := done.back
  have before : Framed s.mem t.mem (child old) 440 := by
    rw [init]
    exact beforeStep_framed _ _ _ _ _
  have engine (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440)
      (depth : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 296).toNat)
      (tok : ∀ i : Fin n, 88 ≤ (off + BitVec.ofNat 64 i.val - 176).toNat) :
      readLE w.mem (vm + off) n = readLE s.mem (vm + off) n := by
    have frame : DisjointRead (child old) 440 (vm + off) n := by
      simpa using (separate clear).field off.toNat n fits
    have slot : DisjointRead (StackPush.slot main 0) 24 (vm + off) n := by
      simpa [StackPush.slot, word] using (itemEngine h).field off.toNat n fits
    rw [mem]
    exact (pushMemory_read (fun i hi => le_trans (by decide) (frame i hi))
      (DisjointRead.atOffsets vm depth) slot _ _ _ _).trans
      ((path.kept frame (DisjointRead.atOffsets vm tok)).trans (before _ _ frame))
  refine ⟨⟨saved, ?_, header, ?_, kept⟩, ?_⟩
  · simp (disch := decide) only [Plain, engine]
    exact initialPlain h
  · simpa [StackPush.slot, word] using slice
  have returned := returnedFrame h
  simp (disch := decide) only [engine, returned.bytes.read, completed, txCopy, List.foldl_cons,
    List.foldl_nil, tokenModel, tokenizer, tokenFields, stacksModel, mainModel, stackStores,
    scriptsModel, assigned, ite_true, eq_self, fields, DisjointRead.read_field,
    BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, Scan.read_eight]
  simp [readLE]

private theorem terminal
    (done : PushedSlice p t (child old) vm main data bytes 0 cap 0 1003 token 0 0 u w)
    (path : ReadOpcode p t (child old) vm data bytes 0 cap token [] 0 0 u)
    (bound : bytes.length ≤ 10000) :
    readLE w.mem (vm + 248) 8 = 0 ∧
    readLE w.mem (vm + 204) 4 = word bytes.length ∧
    readLE w.mem (vm + 184) 8 = word bytes.length := by
  obtain ⟨_, _, _, _, _, _, _, _, result, _⟩ := path
  obtain ⟨lt, parsed⟩ := result.parsed
  have size := (Script.Token.read_consumes parsed).2.2.2
  rw [List.length_cons, List.length_drop, List.length_nil] at size
  have consumed : 0 + token.byteSize = bytes.length := by omega
  have view := done.next.view
  rw [consumed] at view
  refine ⟨?_, ?_, ?_⟩
  · simpa [BitVec.add_assoc, word] using done.next.clear
  · have pos := congrArg (BitVec.ofInt 32) view.cursor
    rw [BitVec.add_assoc, signed32, BitVec.ofInt_toInt, BitVec.ofInt_natCast] at pos
    change (readLE w.mem (vm + 204) 4).truncate 32 = _ at pos
    rw [← Next.readFour, pos]
    apply BitVec.eq_of_toNat_eq
    simp [word, BitVec.zeroExtend]
    omega
  simpa [BitVec.add_assoc, word] using view.size

/-- At the end of the full locking script the depth check passes and
the linked Step advances the opcode index to one before DropN. -/
theorem PushedSlice.drop
    (done : PushedSlice p t (child old) vm main data bytes 0 cap 0 1003 token 0 0 u w)
    (entry : AtStep (incoming s.mem (child old) ra) (child old) fs vm (r 5) (r 14) t)
    (path : ReadOpcode p t (child old) vm data bytes 0 cap token [] 0 0 u)
    (h : Success p live old fs vm pair m r script 0 sigCap main alt s)
    (clear : Clear old vm 440)
    (saved : SavedCalls w.mem (child old) vm (r 5) ra)
    (kept : Preserved live old 296 m w.mem)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : ParseInput p live m old (r 14) data capacity bytes)
    (bound : bytes.length ≤ 10000) :
    StepData live m old vm main (r 5) ra (sliceBase data 0 cap token.opcode)
      (word token.data.length) (sliceCapacity 0 cap token.opcode) 1 w.mem ∧
    CheckedArrives p w (DropAt w.mem (child old) fs vm (r 14) 1) := by
  obtain ⟨post, depth, alt⟩ := done.finalData entry path h clear saved kept
  refine ⟨post, ?_⟩
  obtain ⟨err, cursor, size⟩ := terminal done path bound
  have idx := done.position
  obtain ⟨_, _, _, _, reg, tls, _⟩ := entry
  have method := images.method.after kept
  have engine := (returnedFrame h).engine
  have layout := ctx.access.layout
  have one : readLE w.mem (vm + 296) 8 = 1 := by
    simpa [BitVec.add_assoc] using post.2.2.1.2.1
  have receiver := saved.2.2.2.2.2.2.2
  obtain ⟨pc, rs, flags, out, thread⟩ := w
  obtain ⟨addr, top, base, g, seg, lo, hi, nil, _⟩ := done.back
  dsimp only at addr top base g seg lo hi nil one alt method idx err cursor size depth receiver ⊢
  rw [reg] at g
  rw [tls] at seg
  subst pc thread
  obtain ⟨initial, ⟨pc, a, fl, heap, tls⟩, run, ready, stack, bp, reg, segment, l, u',
    ptr, same⟩ :=
    stackLimit (f := flags) (fs := fs) method.1 method.2.1 (region layout.read env.read)
      engine.1.2.1 top nil receiver one alt
  dsimp only at ready stack bp reg segment l u' ptr same
  subst pc heap tls
  obtain ⟨_, v, route, call⟩ :=
    terminalDone (f := fl) (fs := fs) method.1 method.2.1 (engine.apart method.2.2.1)
      engine.1.2.1 engine.2.1 (region layout.write env.write) stack (bp.trans base)
      (l.trans lo) (u'.trans hi) ptr idx err cursor size depth alt
  rw [reg, g] at call
  exact ⟨initial, v, run.trans route, call⟩

end BtcLean.Impl.ISA.X86.Execute
