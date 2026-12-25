import BtcLean.Impl.ISA.RV64.ExecuteSwitchSequence
import BtcLean.Impl.ISA.RV64.ExecuteDupStep
import BtcLean.Impl.ISA.RV64.ExecuteLockDup

/-!
  # OP_DUP at the start of the RV64 locking script

  The next linked dispatch uses the last unlocking item. Its slot
  number counts earlier pushes, and its payload pointer still refers
  to scriptSig.

  Checked claims:
  * The locking DUP preserves the initial empty signature.
  * All original slices remain at the same indices.
  * The extra slot aliases the top slice, including the capacity.
  * Step reaches its next stack check after consuming just OP_DUP.
    A depth of 1,001 has yet to be rejected there.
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

/-- The first locking DUP preserves every unlocking slot and
duplicates the last nonempty item, including after an initial nil push. -/
theorem executeInitialSwitchDupHolding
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
    (occupied : Span protect main (24 * tokens.length))
    (runtime : Runtime p respond protect (invoke s ra))
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (nonempty : 0 < bytes.length) (size : bytes.length ≤ 10000)
    (seq : Spend.InitialPushSequence bytes tokens) (count : tokens.length ≤ 1000)
    (length : r 11 = word (118 :: pk).length) (small : (118 :: pk).length ≤ 10000) :
    ∃ u, ViaConversion p protect respond (btcdRV64DropNBase + 82) 28 0x5b0457 46
        (invoke s ra) u ∧
      PushReady live m old vm main ra (r 27) (r 10) 1 (118 :: pk) 0 (r 12).toNat tokens.length
        0 0 u ∧
      PushItems p live m old main script sigCap.toNat tokens u.mem ∧
      PushControl vm s.mem u.mem ∧ readLE u.mem (vm + 168) 8 = 0 ∧
      readLE u.mem (vm + 256) 8 = 0 ∧
      CheckedArrives p u (fun w =>
        PushAfter live m old vm main ra (r 27) (r 10) 1 (118 :: pk) 1 (r 12).toNat
          (tokens.length + 1) 0 1 w ∧
        PushItems p live m old main script sigCap.toNat tokens w.mem ∧
        PushControl vm s.mem w.mem ∧ PriorSlots main tokens.length u.mem w.mem ∧
        (DisjointRead (dupBase (dispatchBase old)) 156 pair 48 → Locked vm pair s.mem w.mem) ∧
        ∃ token, tokens.getLast? = some token ∧
          PushItem p live m old main script (tokens.length - 1) (bytes.length - token.byteSize)
            sigCap.toNat token w.mem ∧
          PushItem p live m old main script tokens.length (bytes.length - token.byteSize)
            sigCap.toNat token w.mem) := by
  have nz : r 11 ≠ 0 := by
    rw [length]
    intro eq
    have := congrArg BitVec.toNat eq
    simp [word] at this
    simp only [List.length_cons] at small
    omega
  obtain ⟨u, via, ready, items, control, separator, clearError, locked⟩ :=
    executeInitialSwitchHolding ret env images image first second code dispatch table stack free
      apart away frame array drop regions headers occupied runtime clean nonempty size seq count
      length nz
  refine ⟨u, via, ready, items, control, separator, clearError, ?_⟩
  obtain ⟨token, last, _, _, _, top⟩ := items.lastInitial seq nonempty
  obtain ⟨clear, clearPair⟩ := objectsClear ret apart
  obtain ⟨_, _, _, _, h⟩ := ret
  have read : Script.Token.read 118 pk = some (⟨118, []⟩, pk) := rfl
  have depth : tokens.length - 1 + 1 = tokens.length := by
    have := List.length_pos_of_ne_nil (mt seq.nil_iff.mpr
      (List.ne_nil_of_length_pos nonempty))
    omega
  rw [← depth] at ready
  obtain ⟨w, path, post, original, copy, prev, kept, preserved⟩ :=
    ready.dupHolding top (.inr rfl) (.of h) env images image second code dispatch helper table clear
    free
      frame array deep extra space (by omega) (by decide) small (by simp) read rfl
  rw [show tokens.length - 1 + 2 = tokens.length + 1 by omega] at post
  rw [depth] at prev copy preserved
  have stack := (pushStackOfReturn (.of h) env first free clear frame array).atDepth
    (i := tokens.length) (by omega)
  have fixed : Locked vm pair s.mem u.mem := ⟨locked, separator⟩
  exact ⟨w, path, post, items.keep prev post.kept, control.trans kept, prev,
    fixed.dup preserved h stack clear clearPair away deep, token, last, original, copy⟩

/-- The first OP_DUP preserves the original transaction and both headers
whenever its nested spills miss the external script array. -/
theorem executeSwitchDupHolding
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
    (occupied : Span protect main (24 * tokens.length))
    (runtime : Runtime p respond protect (invoke s ra))
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (nonempty : 0 < bytes.length) (size : bytes.length ≤ 10000)
    (seq : Spend.PushSequence bytes tokens) (count : tokens.length ≤ 1000)
    (length : r 11 = word (118 :: pk).length) (small : (118 :: pk).length ≤ 10000) :
    ∃ u, ViaConversion p protect respond (btcdRV64DropNBase + 82) 28 0x5b0457 46
        (invoke s ra) u ∧
      PushReady live m old vm main ra (r 27) (r 10) 1 (118 :: pk) 0 (r 12).toNat tokens.length
        0 0 u ∧
      PushItems p live m old main script sigCap.toNat tokens u.mem ∧
      PushControl vm s.mem u.mem ∧ readLE u.mem (vm + 168) 8 = 0 ∧
      readLE u.mem (vm + 256) 8 = 0 ∧
      CheckedArrives p u (fun w =>
        PushAfter live m old vm main ra (r 27) (r 10) 1 (118 :: pk) 1 (r 12).toNat
          (tokens.length + 1) 0 1 w ∧
        PushItems p live m old main script sigCap.toNat tokens w.mem ∧
        PushControl vm s.mem w.mem ∧ PriorSlots main tokens.length u.mem w.mem ∧
        (DisjointRead (dupBase (dispatchBase old)) 156 pair 48 → Locked vm pair s.mem w.mem) ∧
        ∃ token, tokens.getLast? = some token ∧
          PushItem p live m old main script (tokens.length - 1) (bytes.length - token.byteSize)
            sigCap.toNat token w.mem ∧
          PushItem p live m old main script tokens.length (bytes.length - token.byteSize)
            sigCap.toNat token w.mem) := by
  exact executeInitialSwitchDupHolding ret env images image first second code dispatch helper
    extra space deep table stack free apart away frame array drop regions headers occupied
    runtime clean nonempty size (.inl seq) count length small

/-- After any nonempty sequence of unlocking pushes, the first
locking OP_DUP preserves every prior slot and appends the same top
slice. The next depth check and locking suffix are still pending. -/
theorem executeSwitchDup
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
    (occupied : Span protect main (24 * tokens.length))
    (runtime : Runtime p respond protect (invoke s ra))
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (nonempty : 0 < bytes.length) (size : bytes.length ≤ 10000)
    (seq : Spend.PushSequence bytes tokens) (count : tokens.length ≤ 1000)
    (length : r 11 = word (118 :: pk).length) (small : (118 :: pk).length ≤ 10000) :
    ∃ u, ViaConversion p protect respond (btcdRV64DropNBase + 82) 28 0x5b0457 46
        (invoke s ra) u ∧
      PushReady live m old vm main ra (r 27) (r 10) 1 (118 :: pk) 0 (r 12).toNat tokens.length
        0 0 u ∧
      PushItems p live m old main script sigCap.toNat tokens u.mem ∧
      PushControl vm s.mem u.mem ∧ readLE u.mem (vm + 168) 8 = 0 ∧
      readLE u.mem (vm + 256) 8 = 0 ∧
      CheckedArrives p u (fun w =>
        PushAfter live m old vm main ra (r 27) (r 10) 1 (118 :: pk) 1 (r 12).toNat
          (tokens.length + 1) 0 1 w ∧
        PushItems p live m old main script sigCap.toNat tokens w.mem ∧
        PushControl vm s.mem w.mem ∧ PriorSlots main tokens.length u.mem w.mem ∧
        ∃ token, tokens.getLast? = some token ∧
          PushItem p live m old main script (tokens.length - 1) (bytes.length - token.byteSize)
            sigCap.toNat token w.mem ∧
          PushItem p live m old main script tokens.length (bytes.length - token.byteSize)
            sigCap.toNat token w.mem) := by
  obtain ⟨u, via, ready, items, control, sep, err, w, path, after, stored,
    fixed, prev, _, last⟩ :=
    executeSwitchDupHolding ret env images image first second code dispatch helper
      extra space deep table stack free apart away frame array drop regions headers occupied
      runtime clean nonempty size seq count length small
  exact ⟨u, via, ready, items, control, sep, err, w, path, after, stored, fixed, prev, last⟩

end BtcLean.Impl.ISA.RV64.Execute
