import BtcLean.Impl.ISA.RV64.ExecuteSwitchDup

/-!
  # Two unlocking items and the locking OP_DUP on RV64

  The first two payloads may serve as a signature and public key.
  The interpreter treats both as byte slices here. No validity of
  either encoding or of a subsequent signature check is assumed.

  Checked claims:
  * An empty signature and nonempty key survive the switch and DUP.
  * Slot zero holds the first item, followed by two aliases of the second.
  * With a nonempty locking suffix, Step checks depth three and
    the Execute loop calls Step again at locking byte one.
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
  {tokens : List Script.Token} {out : Memory} {pk : List UInt8}

/-- The unlocking pair reaches its first locking DUP with a nil
or nonempty signature and the original nonempty key. -/
theorem executeInitialPairDupHolding {sig key : Script.Token}
    (ret : Returned p live respond old vm pair main alt r m script (word bytes.length) sigCap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (first : ParseInput p live m old (r 27) script sigCap bytes)
    (second : ParseInput p live m old (r 27) (r 10) (r 12) (118 :: pk))
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (helper : Loaded live old m btcdRV64DupNBase btcdRV64DupN
      (TextAccess p btcdRV64DupNBase btcdRV64DupN.size))
    (extra : ∀ a k, Span live a k → DisjointRead old 296 a k →
      DisjointRead (dupBase (dispatchBase old)) 156 a k)
    (space : (readLE m (r 27 + 16) 8).toNat < (dupBase (dispatchBase old) + 128).toNat)
    (deep : DupFrame p (dispatchBase old) vm main 1003)
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (away : DisjointRead (dispatchBase old) 136 pair 48)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (drop : DropImages p live old m)
    (regions : DropLive live protect old vm main) (headers : Span protect pair 48)
    (occupied : Span protect main (48))
    (runtime : Runtime p respond protect (invoke s ra))
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (nonempty : 0 < bytes.length) (size : bytes.length ≤ 10000)
    (seq : Spend.InitialPushSequence bytes [sig, key]) (nextByte : 0 < pk.length)
    (length : r 11 = word (118 :: pk).length) (small : (118 :: pk).length ≤ 10000) :
    ∃ u, ViaConversion p protect respond (btcdRV64DropNBase + 82) 28 0x5b0457 46
        (invoke s ra) u ∧
      PushReady live m old vm main ra (r 27) (r 10) 1 (118 :: pk) 0 (r 12).toNat 2 0 0 u ∧
      PushItems p live m old main script sigCap.toNat [sig, key] u.mem ∧
      CheckedArrives p u (fun w =>
        PushReady live m old vm main ra (r 27) (r 10) 1 (118 :: pk) 1 (r 12).toNat 3 1 1 w ∧
        PushItem p live m old main script 0 0 sigCap.toNat sig w.mem ∧
        PushItem p live m old main script 1 sig.byteSize sigCap.toNat key w.mem ∧
        PushItem p live m old main script 2 sig.byteSize sigCap.toNat key w.mem ∧
        PushControl vm s.mem w.mem ∧
        (DisjointRead (dupBase (dispatchBase old)) 156 pair 48 →
          Locked vm pair s.mem w.mem)) := by
  obtain ⟨u, via, ready, items, _, _, _, w, path, post, allItems, control, _,
    fixed, last, eq, top, copy⟩ :=
    executeInitialSwitchDupHolding (tokens := [sig, key]) ret env images image first second
      code dispatch
      helper extra space deep table
      stack free apart away frame array drop regions headers occupied runtime clean nonempty size
      seq (by simp) length small
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, h⟩ := ret
  have engine := (returnedFrame h).engine
  have sep := (pushStackOfReturn (.of h) env first free clear frame array).away
  obtain ⟨x, run, step, slots, kept, mem⟩ :=
    post.resumeEffect second env images image engine clear sep small (by simp [nextByte])
      (by simp)
  obtain rfl : key = last := Option.some.inj eq
  have consumed := seq.parses
  rw [Spend.Parses, seq.readAll] at consumed
  have start : bytes.length - key.byteSize = sig.byteSize := by simp [← consumed]
  rw [start] at top copy
  refine ⟨u, via, ready, items, x, path.trans run, step, ?_,
    top.keep slots (by simp) step.kept, copy.keep slots (by simp) step.kept,
    control.trans kept, ?_⟩
  · have earlier := (allItems 0 (by simp))
    exact earlier.keep (d := 3) slots (by decide) step.kept
  intro gap
  rw [mem]
  exact (fixed gap).ordinalStore _

/-- The locking Step after DUP retains the transaction and both original
script headers whenever the subcall frame misses the header array. -/
theorem executePairDupHolding {sig key : Script.Token}
    (ret : Returned p live respond old vm pair main alt r m script (word bytes.length) sigCap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (first : ParseInput p live m old (r 27) script sigCap bytes)
    (second : ParseInput p live m old (r 27) (r 10) (r 12) (118 :: pk))
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (helper : Loaded live old m btcdRV64DupNBase btcdRV64DupN
      (TextAccess p btcdRV64DupNBase btcdRV64DupN.size))
    (extra : ∀ a k, Span live a k → DisjointRead old 296 a k →
      DisjointRead (dupBase (dispatchBase old)) 156 a k)
    (space : (readLE m (r 27 + 16) 8).toNat < (dupBase (dispatchBase old) + 128).toNat)
    (deep : DupFrame p (dispatchBase old) vm main 1003)
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (away : DisjointRead (dispatchBase old) 136 pair 48)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (drop : DropImages p live old m)
    (regions : DropLive live protect old vm main) (headers : Span protect pair 48)
    (occupied : Span protect main (48))
    (runtime : Runtime p respond protect (invoke s ra))
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (nonempty : 0 < bytes.length) (size : bytes.length ≤ 10000)
    (seq : Spend.PushSequence bytes [sig, key]) (nextByte : 0 < pk.length)
    (length : r 11 = word (118 :: pk).length) (small : (118 :: pk).length ≤ 10000) :
    ∃ u, ViaConversion p protect respond (btcdRV64DropNBase + 82) 28 0x5b0457 46
        (invoke s ra) u ∧
      PushReady live m old vm main ra (r 27) (r 10) 1 (118 :: pk) 0 (r 12).toNat 2 0 0 u ∧
      PushItems p live m old main script sigCap.toNat [sig, key] u.mem ∧
      CheckedArrives p u (fun w =>
        PushReady live m old vm main ra (r 27) (r 10) 1 (118 :: pk) 1 (r 12).toNat 3 1 1 w ∧
        PushItem p live m old main script 0 0 sigCap.toNat sig w.mem ∧
        PushItem p live m old main script 1 sig.byteSize sigCap.toNat key w.mem ∧
        PushItem p live m old main script 2 sig.byteSize sigCap.toNat key w.mem ∧
        PushControl vm s.mem w.mem ∧
        (DisjointRead (dupBase (dispatchBase old)) 156 pair 48 →
          Locked vm pair s.mem w.mem)) := by
  exact executeInitialPairDupHolding ret env images image first second code dispatch helper
    extra space deep table stack free apart away frame array drop regions headers occupied
    runtime clean nonempty size (.inl seq) nextByte length small

/-- Two unlocking pushes followed by OP_DUP and a nonempty suffix
reach the next locking Step with the first item and two identical
second items. The byte cursor, opcode index and charge are all one. -/
theorem executePairDup {sig key : Script.Token}
    (ret : Returned p live respond old vm pair main alt r m script (word bytes.length) sigCap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (first : ParseInput p live m old (r 27) script sigCap bytes)
    (second : ParseInput p live m old (r 27) (r 10) (r 12) (118 :: pk))
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (helper : Loaded live old m btcdRV64DupNBase btcdRV64DupN
      (TextAccess p btcdRV64DupNBase btcdRV64DupN.size))
    (extra : ∀ a k, Span live a k → DisjointRead old 296 a k →
      DisjointRead (dupBase (dispatchBase old)) 156 a k)
    (space : (readLE m (r 27 + 16) 8).toNat < (dupBase (dispatchBase old) + 128).toNat)
    (deep : DupFrame p (dispatchBase old) vm main 1003)
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (away : DisjointRead (dispatchBase old) 136 pair 48)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (drop : DropImages p live old m)
    (regions : DropLive live protect old vm main) (headers : Span protect pair 48)
    (occupied : Span protect main (48))
    (runtime : Runtime p respond protect (invoke s ra))
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (nonempty : 0 < bytes.length) (size : bytes.length ≤ 10000)
    (seq : Spend.PushSequence bytes [sig, key]) (nextByte : 0 < pk.length)
    (length : r 11 = word (118 :: pk).length) (small : (118 :: pk).length ≤ 10000) :
    ∃ u, ViaConversion p protect respond (btcdRV64DropNBase + 82) 28 0x5b0457 46
        (invoke s ra) u ∧
      PushReady live m old vm main ra (r 27) (r 10) 1 (118 :: pk) 0 (r 12).toNat 2 0 0 u ∧
      PushItems p live m old main script sigCap.toNat [sig, key] u.mem ∧
      CheckedArrives p u (fun w =>
        PushReady live m old vm main ra (r 27) (r 10) 1 (118 :: pk) 1 (r 12).toNat 3 1 1 w ∧
        PushItem p live m old main script 0 0 sigCap.toNat sig w.mem ∧
        PushItem p live m old main script 1 sig.byteSize sigCap.toNat key w.mem ∧
        PushItem p live m old main script 2 sig.byteSize sigCap.toNat key w.mem ∧
        PushControl vm s.mem w.mem) := by
  obtain ⟨u, via, ready, items, x, path, step, original, top, copy, ctrl, _⟩ :=
    executePairDupHolding ret env images image first second code dispatch helper extra space
      deep table stack free apart away frame array drop regions headers occupied runtime clean
      nonempty size seq nextByte length small
  exact ⟨u, via, ready, items, x, path, step, original, top, copy, ctrl⟩

end BtcLean.Impl.ISA.RV64.Execute
