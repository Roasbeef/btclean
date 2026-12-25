import BtcLean.Impl.ISA.X86.ExecutePushFinish

/-!
  # From the last data push to the x86-64 final condition check

  The script has no remaining bytes. The stack depth still counts
  tokens, and the final condition will read only the top slice.
  The sole runtime call so far in Execute boxes the ignored DropN error.

  Checked claims:
  * With a protected top header and the required caller and engine
    fields, the condition call receives that exact last slice.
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

/-- The final push on a plain locking script reaches the linked
condition call with the top item intact. Across the conversion
only that stack header needs to remain live. -/
theorem PushResult.condition
    (done : PushResult p live m old fs vm main (r 5) ra (r 14) (r 0) 1 bytes (r 1).toNat
      tokens t)
    (path : CheckedTrace p (invoke s ra) t) (control : PushControl vm s.mem t.mem)
    (h : Success p live old fs vm pair m r script 0 sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) (r 0) (r 1) bytes)
    (clear : Clear old vm 440) (free : StackClear live old)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (drop : DropImages p live old m)
    (regions : DropLive live protect old vm (StackPush.slot main (tokens.length - 1)))
    (runtime : Runtime p respond protect (invoke s ra))
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (bound : bytes.length ≤ 10000) (depth : tokens.length ≤ 1000) :
    ∃ u token, tokens.getLast? = some token ∧
      (0 < token.data.length ∧ token.data.length ≤ 520) ∧
      Spend.pushTruth tokens = Script.castToBool token.data ∧
      PushItem p t.mem main (r 0) bytes.length (bytes.length - token.byteSize)
        (r 1).toNat (tokens.length - 1) token ∧
      ViaConversion p protect respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 (invoke s ra) u ∧
      PushCondition live m old fs vm main (r 5) ra (r 14)
        (sliceBase (r 0) (bytes.length - token.byteSize) (r 1).toNat token.opcode)
        (word token.data.length)
        (sliceCapacity (bytes.length - token.byteSize) (r 1).toNat token.opcode)
        (tokens.length - 1) u := by
  obtain ⟨token, last, size, truth, item⟩ := done.top
  have nz : 0 < tokens.length := List.length_pos_of_ne_nil (by rintro rfl; simp at last)
  obtain ⟨plain, off⟩ := done.plain control h clean
  have engine := (returnedFrame h).engine
  have space := PushSpace.ofReturned (.of h) env image ctx outside
  have support := frameAccess image ctx
  obtain ⟨_, v, steps, call⟩ := done.drop engine env images ctx bound depth
  obtain ⟨u, via, dropped, keep⟩ :=
    call.afterLive (path.trans steps) done.kept engine env support drop regions free runtime
  have data : PushData live m old vm main
      (sliceBase (r 0) (bytes.length - token.byteSize) (r 1).toNat token.opcode)
      (word token.data.length)
      (sliceCapacity (bytes.length - token.byteSize) (r 1).toNat token.opcode)
      1 (tokens.length - 1) t.mem :=
    ⟨plain, off, by rw [Nat.sub_add_cancel nz]; exact done.header, item.header, done.kept⟩
  have slot := outside.storeField (24 * (tokens.length - 1)) 24 (by omega)
  have away := space.away.storeField (24 * (tokens.length - 1)) 24 (by omega)
  obtain ⟨saved, retained⟩ := data.dropped done.saved regions free clear slot away engine keep
  obtain ⟨_, w, run, final⟩ :=
    retained.finish saved dropped engine env images support clear free slot away
  exact ⟨w, token, last, size, truth, item, via.append run, final⟩

end BtcLean.Impl.ISA.X86.Execute
