import BtcLean.Impl.ISA.X86.ExecutePushPop

/-!
  # The last pushed payload controls x86-64 btcd PopBool

  The top item points into the original locking script. The DropN
  conversion preserves its slice and the caller's protected script
  bytes, so PopBool reads the original payload after removing it.

  Checked claims:
  * PopBool returns the Boolean cast of the last payload, leaves
    one fewer item on the main stack and reports no error.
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

/-- The final condition test pops the last pushed item. Its result is
the Script truth value of the full sequence, with depth reduced by one. -/
theorem PushResult.observed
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
    (checks : CheckImages p live old m)
    (regions : DropLive live protect old vm (StackPush.slot main (tokens.length - 1)))
    (runtime : Runtime p respond protect (invoke s ra))
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (bound : bytes.length ≤ 10000) (depth : tokens.length ≤ 1000) :
    ∃ v, ViaConversion p protect respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 (invoke s ra) v ∧
      ObservedAt live m old fs vm (r 5) ra (r 14)
        (if Spend.pushTruth tokens then 1 else 0) (tokens.length - 1) v := by
  obtain ⟨u, token, _, ⟨pos, size⟩, truth, item, via, cond⟩ :=
    done.condition path control h env images image ctx clear free outside drop regions runtime
      clean bound depth
  have support := frameAccess image ctx
  have slot := outside.storeField (24 * (tokens.length - 1)) 24 (by omega)
  obtain ⟨_, a, pop, removed⟩ :=
    cond.remove (by omega) h env checks support clear slot free
  have kept : Preserved live old 296 m a.mem := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, keep⟩ := removed
    exact keep
  have contents (j : Nat) (hj : j < token.data.length) :
      a.mem (sliceBase (r 0) (bytes.length - token.byteSize) (r 1).toNat token.opcode + word j) =
        token.data[j].toBitVec := by
    obtain ⟨_, ptr, fits⟩ := item.source pos
    have span := ctx.backing.field _ token.data.length fits
    have gap := ctx.outside.1.field _ token.data.length fits
    have value := item.contents j hj
    rw [ptr] at value ⊢
    exact (kept.byte span gap hj).trans ((done.kept.byte span gap hj).symm.trans value)
  obtain ⟨_, v, scan, _, ret, result⟩ :=
    removed.payload env checks support (item.readable pos) size contents
  rw [truth]
  exact ⟨v, via.append (pop.trans (scan.tail ret)), result⟩

end BtcLean.Impl.ISA.X86.Execute
