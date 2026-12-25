import BtcLean.Impl.ISA.X86.ExecuteSwitchSequence
import BtcLean.Impl.ISA.X86.ExecuteDupStep

/-!
  # A locking OP_DUP after x86-64 btcd unlocking pushes

  Checked claims:
  * The locking DUP preserves the initial empty signature.
  * The script switch preserves the unlocking items in order.
  * The first locking opcode copies the final slice header and
    charges one operation before the stack limit test.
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

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)

/-- The last pushed item begins just after the preceding token encodings. -/
theorem PushItems.lastSlot
    (items : PushItems p heap main data bytes.length cap (prior ++ [token])) :
    PushItem p heap main data bytes.length (pushWidth prior) cap prior.length token := by
  simpa using items prior.length (by simp)

/-- The first locking DUP preserves the original script
headers and duplicates the same final key after either initial push. -/
theorem executeInitialSwitchDupHolding
    (ret : Returned p live respond old fs vm pair main alt r f m script (word bytes.length)
      sigCap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (first : ParseInput p live m old (r 14) script sigCap bytes)
    (second : ParseInput p live m old (r 14) (r 0) (r 1) (118 :: pk))
    (code : DispatchImages p live old m)
    (helper : Loaded live old m btcdAMD64DupNBase btcdAMD64DupN
      (UserSpan p.executable btcdAMD64DupNBase btcdAMD64DupN.size))
    (deep : DupFrame p live old vm main 1003)
    (room : (readLE m (r 14 + 16) 8).toNat < (dupBase (child old) + 128).toNat)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (drop : DropImages p live old m) (regions : SwitchLive live protect old vm pair main)
    (occupied : Span protect main (24 * (prior.length + 1)))
    (runtime : Runtime p respond protect (invoke s ra))
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (nonempty : 0 < bytes.length) (bound : bytes.length ≤ 10000)
    (seq : Spend.InitialPushSequence bytes (prior ++ [token])) (depth : prior.length + 1 ≤ 1000)
    (length : r 3 = word (118 :: pk).length) (small : (118 :: pk).length ≤ 10000)
    (parsed : Spend.Parses (118 :: pk)) :
    ∃ v, ViaConversion p protect respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46
        (invoke s ra) v ∧
      PushReady live m old fs vm main (r 5) ra (r 14) (r 0) 1 (118 :: pk) 0 (r 1).toNat
        (prior.length + 1) 0 0 v ∧
      PushItems p v.mem main script bytes.length sigCap.toNat (prior ++ [token]) ∧
      LockFields vm pair s.mem v.mem ∧ readLE v.mem (vm + 168) 8 = 0 ∧ Spend.Parses pk ∧
      ∃ u, ReadOpcode p v (child old) vm (r 0) (118 :: pk) 0 (r 1).toNat dupToken pk 0 0 u ∧
        Returns p u (fun w =>
          DupAfter live m old fs vm main (r 5) ra (r 14) (r 0) 1 (118 :: pk) 0 (r 1).toNat
            prior.length 0 0 (sliceBase script (pushWidth prior) sigCap.toNat token.opcode)
            (word token.data.length) (sliceCapacity (pushWidth prior) sigCap.toNat token.opcode)
            v u w ∧
          PushItems p w.mem main script bytes.length sigCap.toNat (prior ++ [token]) ∧
          PushItem p w.mem main script bytes.length (pushWidth prior) sigCap.toNat
            (prior.length + 1) token) := by
  have nz : r 3 ≠ 0 := length.symm ▸ nonzeroScript (by simp) small
  have len : (prior ++ [token]).length = prior.length + 1 := by simp
  obtain ⟨v, via, ready, _, _, reset, items, kept⟩ :=
    executeInitialSwitchHolding ret env images image first second code stack free apart outside
      drop regions (by rw [len]; exact occupied) runtime clean nonempty bound seq
      (by rw [len]; exact depth) length nz (by simp) parsed
  rw [len] at ready
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, h⟩ := ret
  obtain ⟨suffix, u, read, pc, w, run, op, last, after, _, copy⟩ :=
    ready.dup (count := 0) items.lastSlot first (.of h) env images image second code helper deep
      room
      free clear outside small (by decide) depth rfl
  exact ⟨v, via, ready, items, kept, reset, suffix, u, read, pc, w, run, op, last, after,
    items.keep first ready.kept after.kept (by rw [len]; exact after.previous), copy⟩

/-- The first locking instruction duplicates the last unlocking
slice, with the constructor fields intact on entry to that Step. -/
theorem executeSwitchDupHolding
    (ret : Returned p live respond old fs vm pair main alt r f m script (word bytes.length)
      sigCap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (first : ParseInput p live m old (r 14) script sigCap bytes)
    (second : ParseInput p live m old (r 14) (r 0) (r 1) (118 :: pk))
    (code : DispatchImages p live old m)
    (helper : Loaded live old m btcdAMD64DupNBase btcdAMD64DupN
      (UserSpan p.executable btcdAMD64DupNBase btcdAMD64DupN.size))
    (deep : DupFrame p live old vm main 1003)
    (room : (readLE m (r 14 + 16) 8).toNat < (dupBase (child old) + 128).toNat)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (drop : DropImages p live old m) (regions : SwitchLive live protect old vm pair main)
    (occupied : Span protect main (24 * (prior.length + 1)))
    (runtime : Runtime p respond protect (invoke s ra))
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (nonempty : 0 < bytes.length) (bound : bytes.length ≤ 10000)
    (seq : Spend.PushSequence bytes (prior ++ [token])) (depth : prior.length + 1 ≤ 1000)
    (length : r 3 = word (118 :: pk).length) (small : (118 :: pk).length ≤ 10000)
    (parsed : Spend.Parses (118 :: pk)) :
    ∃ v, ViaConversion p protect respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46
        (invoke s ra) v ∧
      PushReady live m old fs vm main (r 5) ra (r 14) (r 0) 1 (118 :: pk) 0 (r 1).toNat
        (prior.length + 1) 0 0 v ∧
      PushItems p v.mem main script bytes.length sigCap.toNat (prior ++ [token]) ∧
      LockFields vm pair s.mem v.mem ∧ readLE v.mem (vm + 168) 8 = 0 ∧ Spend.Parses pk ∧
      ∃ u, ReadOpcode p v (child old) vm (r 0) (118 :: pk) 0 (r 1).toNat dupToken pk 0 0 u ∧
        Returns p u (fun w =>
          DupAfter live m old fs vm main (r 5) ra (r 14) (r 0) 1 (118 :: pk) 0 (r 1).toNat
            prior.length 0 0 (sliceBase script (pushWidth prior) sigCap.toNat token.opcode)
            (word token.data.length) (sliceCapacity (pushWidth prior) sigCap.toNat token.opcode)
            v u w ∧
          PushItems p w.mem main script bytes.length sigCap.toNat (prior ++ [token]) ∧
          PushItem p w.mem main script bytes.length (pushWidth prior) sigCap.toNat
            (prior.length + 1) token) := by
  exact executeInitialSwitchDupHolding ret env images image first second code helper deep room
    stack free apart outside drop regions occupied runtime clean nonempty bound (.inl seq)
    depth length small parsed

/-- A locking OP_DUP reads the last unlocking payload and duplicates
its header. All earlier items survive. The depth check is still pending. -/
theorem executeSwitchDup
    (ret : Returned p live respond old fs vm pair main alt r f m script (word bytes.length)
      sigCap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (first : ParseInput p live m old (r 14) script sigCap bytes)
    (second : ParseInput p live m old (r 14) (r 0) (r 1) (118 :: pk))
    (code : DispatchImages p live old m)
    (helper : Loaded live old m btcdAMD64DupNBase btcdAMD64DupN
      (UserSpan p.executable btcdAMD64DupNBase btcdAMD64DupN.size))
    (deep : DupFrame p live old vm main 1003)
    (room : (readLE m (r 14 + 16) 8).toNat < (dupBase (child old) + 128).toNat)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (drop : DropImages p live old m) (regions : SwitchLive live protect old vm pair main)
    (occupied : Span protect main (24 * (prior.length + 1)))
    (runtime : Runtime p respond protect (invoke s ra))
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (nonempty : 0 < bytes.length) (bound : bytes.length ≤ 10000)
    (seq : Spend.PushSequence bytes (prior ++ [token])) (depth : prior.length + 1 ≤ 1000)
    (length : r 3 = word (118 :: pk).length) (small : (118 :: pk).length ≤ 10000)
    (parsed : Spend.Parses (118 :: pk)) :
    ∃ v, ViaConversion p protect respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46
        (invoke s ra) v ∧
      PushReady live m old fs vm main (r 5) ra (r 14) (r 0) 1 (118 :: pk) 0 (r 1).toNat
        (prior.length + 1) 0 0 v ∧
      PushItems p v.mem main script bytes.length sigCap.toNat (prior ++ [token]) ∧
      Spend.Parses pk ∧
      ∃ u, ReadOpcode p v (child old) vm (r 0) (118 :: pk) 0 (r 1).toNat dupToken pk 0 0 u ∧
        Returns p u (fun w =>
          DupAfter live m old fs vm main (r 5) ra (r 14) (r 0) 1 (118 :: pk) 0 (r 1).toNat
            prior.length 0 0 (sliceBase script (pushWidth prior) sigCap.toNat token.opcode)
            (word token.data.length) (sliceCapacity (pushWidth prior) sigCap.toNat token.opcode)
            v u w ∧
          PushItems p w.mem main script bytes.length sigCap.toNat (prior ++ [token]) ∧
          PushItem p w.mem main script bytes.length (pushWidth prior) sigCap.toNat
            (prior.length + 1) token) := by
  obtain ⟨v, run, ready, items, _, _, rest⟩ :=
    executeSwitchDupHolding ret env images image first second code helper deep room stack free
      apart outside drop regions occupied runtime clean nonempty bound seq depth length small parsed
  exact ⟨v, run, ready, items, rest⟩

end BtcLean.Impl.ISA.X86.Execute
