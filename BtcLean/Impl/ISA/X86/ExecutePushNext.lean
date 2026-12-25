import BtcLean.Impl.ISA.X86.ExecutePushItem

/-!
  # From the first x86-64 data push to the next Step

  The selected script can be either the unlocking or the locking
  script. The first data push can be direct or prefixed. No assumption
  on the width of the next token is needed.

  Checked claims:
  * With a nonempty suffix, Execute reaches the next Step at the
    first token's encoded size, with opcode index one, zero charged
    operations and the first stack item intact.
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

/-- A first data push followed by more bytes reaches the next
Step call at the beginning of the entire remaining suffix.
The first slice, including its data, is still on the main stack. -/
theorem FirstPush.nextStep
    (first : FirstPush p live m old fs vm main (r 5) ra (r 14) data bytes capacity.toNat
      token rest s u)
    (h : Success p live old fs vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) data capacity bytes)
    (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (bound : bytes.length ≤ 10000) (more : rest ≠ []) :
    bytes.drop token.byteSize = rest ∧
    CheckedArrives p (invoke s ra) (fun w =>
      PushReady live m old fs vm main (r 5) ra (r 14) data (if len = 0 then 1 else 0)
        bytes token.byteSize capacity.toNat 1 1 0 w ∧
      PushItem p w.mem main data bytes.length 0 capacity.toNat 0 token) := by
  obtain ⟨t, start, entry, path, _, v, run, _, last, done, saved, err, kept⟩ := first
  have suffix : bytes.drop token.byteSize = rest := by simpa using path.suffix
  have valid : Spend.Parses rest := by
    obtain ⟨_, _, _, _, _, _, _, _, result, _⟩ := path
    obtain ⟨lt, read⟩ := result.parsed
    have full : Spend.Parses (bytes.drop 0) := by simpa using ctx.valid
    obtain ⟨_, _, actual, tail⟩ := full.read lt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (actual.symm.trans read))
    exact tail
  have engine := (returnedFrame h).engine
  have access := StepAccess.ofParseInput env images image ctx engine free clear
  have space := PushSpace.ofReturned (.of h) env image ctx outside
  have initial := entry.pushContext h image code free clear
  obtain ⟨_, _, _, _, thread, tls, _⟩ := entry
  rw [← thread] at access
  obtain ⟨_, w, steps, ready, same⟩ := done.nextStep path access space engine free images
    saved err kept initial (by decide) bound valid more
  rw [thread, tls, Nat.zero_add] at ready
  exact ⟨suffix, by change btcdAMD64ExecuteBase.toNat < 2 ^ 47; decide, w,
    ((start.trans path.trace).trans (run.tail last)).trans steps, ready,
    (done.item path ctx.fits).keep ctx kept ready.kept same⟩

end BtcLean.Impl.ISA.X86.Execute
