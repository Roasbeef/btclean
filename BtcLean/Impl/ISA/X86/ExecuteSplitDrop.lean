import BtcLean.Impl.ISA.X86.ExecuteSwitchStep

/-!
  # A terminal data push with an inherited depth

  The opcode ordinal is zero within each one-token script. The stack
  can already contain the preceding script's item.

  Checked claims:
  * At any terminal ordinal the depth test advances the opcode index.
  * At aggregate depth at most 1,000, Step calls DropN with ordinal one.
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

variable {tokens prior more : List Script.Token}

open BtcLean.Impl.ISA.RV64.Execute (Plain completedStep completedStep_framed)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

variable {protect : Word → Prop} {heap : Memory} {buf : Word} {pk : List UInt8}

private theorem terminal
    (done : PushedSlice p t (child old) vm main data bytes 0 cap d 1003 token 0 0 u w)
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

/-- Step checks the combined depth and calls DropN with the
successor of the current ordinal when the script is exhausted. -/
theorem terminalDepthAt
    (back : w.pc = btcdAMD64EngineStepBase + 331 ∧ w.regs 4 = child old + 128 ∧
      w.regs 5 = child old + 368 ∧ w.regs 14 = g ∧ w.fsBase = fs ∧
      w.regs 46 = 0 ∧ w.regs 47 = 0 ∧ w.regs 0 = 0)
    (receiver : readLE w.mem (child old + 384) 8 = vm)
    (idx : readLE w.mem (vm + 160) 8 = ordinal)
    (err : readLE w.mem (vm + 248) 8 = 0)
    (cursor : readLE w.mem (vm + 204) 4 = len)
    (size : readLE w.mem (vm + 184) 8 = len)
    (one : readLE w.mem (vm + 296) 8 = word (d + 1))
    (kept : Preserved live old 296 m w.mem)
    (engine : Allocated p live old vm 440)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : ParseInput p live m old g data capacity bytes)
    (allowed : d + 1 ≤ 1000)
    (depth : readLE w.mem (vm + 360) 8 = 0) (alt : readLE w.mem (vm + 328) 8 = 0) :
    CheckedArrives p w (DropAt w.mem (child old) fs vm g (ordinal + 1)) := by
  have method := images.method.after kept
  have layout := ctx.access.layout
  obtain ⟨pc, rs, flags, out, thread⟩ := w
  obtain ⟨addr, top, base, g', seg, lo, hi, nil⟩ := back
  dsimp only at addr top base g' seg lo hi nil one alt method idx err cursor size depth receiver ⊢
  subst pc thread
  obtain ⟨initial, ⟨pc, a, fl, heap, tls⟩, run, ready, stack, bp, reg, segment, l, u',
    ptr, same⟩ :=
    stackLimitWithin (f := flags) (fs := fs) method.1 method.2.1 (region layout.read env.read)
      engine.1.2.1 top nil receiver one allowed alt
  dsimp only at ready stack bp reg segment l u' ptr same
  subst pc heap tls
  obtain ⟨_, v, route, call⟩ :=
    terminalDone (f := fl) (fs := fs) method.1 method.2.1 (engine.apart method.2.2.1)
      engine.1.2.1 engine.2.1 (region layout.write env.write) stack (bp.trans base)
      (l.trans lo) (u'.trans hi) ptr idx err cursor size depth alt
  rw [reg, g'] at call
  exact ⟨initial, v, run.trans route, call⟩

/-- After a successful one-token opcode, Step checks the actual
combined depth, advances the ordinal and calls DropN at exhaustion. -/
theorem terminalDepth
    (back : w.pc = btcdAMD64EngineStepBase + 331 ∧ w.regs 4 = child old + 128 ∧
      w.regs 5 = child old + 368 ∧ w.regs 14 = g ∧ w.fsBase = fs ∧
      w.regs 46 = 0 ∧ w.regs 47 = 0 ∧ w.regs 0 = 0)
    (receiver : readLE w.mem (child old + 384) 8 = vm)
    (idx : readLE w.mem (vm + 160) 8 = 0)
    (err : readLE w.mem (vm + 248) 8 = 0)
    (cursor : readLE w.mem (vm + 204) 4 = len)
    (size : readLE w.mem (vm + 184) 8 = len)
    (one : readLE w.mem (vm + 296) 8 = word (d + 1))
    (kept : Preserved live old 296 m w.mem)
    (engine : Allocated p live old vm 440)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : ParseInput p live m old g data capacity bytes)
    (allowed : d + 1 ≤ 1000)
    (depth : readLE w.mem (vm + 360) 8 = 0) (alt : readLE w.mem (vm + 328) 8 = 0) :
    CheckedArrives p w (DropAt w.mem (child old) fs vm g 1) :=
  terminalDepthAt (ordinal := 0) back receiver idx err cursor size one kept engine env images ctx
    allowed depth alt

/-- At either script boundary a terminal push with no pending
conditionals reaches DropN after incrementing the opcode ordinal. -/
theorem PushAfter.singleDrop
    (post : PushAfter p live m old vm main bp ra data bytes 0 cap d token 0 0 t u w)
    (path : ReadOpcode p t (child old) vm data bytes 0 cap token [] 0 0 u)
    (reg : t.regs 14 = g) (tls : t.fsBase = fs)
    (engine : Allocated p live old vm 440)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : ParseInput p live m old g data capacity bytes)
    (bound : bytes.length ≤ 10000) (allowed : d + 1 ≤ 1000)
    (depth : readLE w.mem (vm + 360) 8 = 0) (alt : readLE w.mem (vm + 328) 8 = 0) :
    CheckedArrives p w (DropAt w.mem (child old) fs vm g 1) := by
  have done := post.done
  obtain ⟨err, cursor, size⟩ := terminal done path bound
  obtain ⟨addr, top, base, g', seg, lo, hi, nil, _⟩ := done.back
  apply terminalDepth ⟨addr, top, base, g'.trans reg, seg.trans tls, lo, hi, nil⟩
    post.saved.2.2.2.2.2.2.2 done.position err cursor size _ post.kept engine env images ctx
    allowed depth alt
  simpa [BitVec.add_assoc] using done.back.2.2.2.2.2.2.2.2.2.2.1.2.1

end BtcLean.Impl.ISA.X86.Execute
