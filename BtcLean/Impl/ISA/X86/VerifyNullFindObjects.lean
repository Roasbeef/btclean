import BtcLean.Impl.ISA.X86.VerifyNullFindMeasure
import BtcLean.Impl.ISA.X86.VerifyUnlockFindReturn

/-!
  # The x86-64 deletion inputs built from OP_0

  The stack slot has zero length. The search object contains one byte.
  We use the real stack and the checked writes to recover both script objects.

  Checked claims:
  * The count test reads 1 for the pattern and 25 for the locking script.
  * Both scripts and the linked images survive the prologue and loop writes.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open VerifyWitness (sp low)
open Eval.Deletion Eval.InlineInsert
open BtcLean.Script (payToPubKeyHashScript)

set_option maxRecDepth 65536

variable {hash key : List UInt8} {m heap : Memory} {array cursor data : Word}
  {r : Nat → Word} {bytes frag : List UInt8} {flags : Script.Flags}
  {i n h deleted : Nat} {origin start v u entry s t z stub back done out x y : State}
  {last first middle after : State}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The helper holds the 25-byte program and the one-byte OP_0
pattern in distinct inline objects. The original signature slot was
null and provided no payload allocation. -/
structure NullFindObjects (hash : List UInt8) (m : Memory) : Prop where
  /-- The checked images and reader belong to the actual null caller. -/
  source : NullSource hash m
  /-- The first argument's count is direct. -/
  length : readLE m (scriptCode + 28) 4 = word 25
  /-- The first argument contains the locking script. -/
  script : Core.ScriptRange m scriptCode (scriptCode + 25) (payToPubKeyHashScript hash)
  /-- The second argument has exactly one byte. -/
  count : readLE m (pushObject + 28) 4 = word 1
  /-- The single byte encodes the empty push. -/
  pattern : Core.ScriptRange m pushObject (pushObject + 1) [0]

/-- The measured count and both scripts come from the builder return. -/
theorem NullBuiltPush.objects
    (b : NullBuiltPush flags hash key array origin start t done last) :
    NullFindObjects hash last.mem :=
  ⟨b.pushed.source, b.pushed.inlineCode, b.pushed.locking.2, b.pushLength, b.pushed.returned.bytes⟩

/-- The nested reader and helper scratch are disjoint from both
inline objects and every external read needed for the scan. -/
theorem NullFindObjects.afterFrame (p : NullFindObjects hash m) (size : hash.length = 20)
    (frame : Scan.Framed m heap findScratch 288) : NullFindObjects hash heap := by
  refine ⟨p.source.after fun a k ext => frame a k (ext.2.storeField 3592 288 (by decide)),
    (frame _ _ (separate (by decide) (by decide) (by decide))).trans p.length,
    p.script.after ?_, (frame _ _ (separate (by decide) (by decide) (by decide))).trans p.count,
    p.pattern.after ?_⟩
  · intro i hi
    rw [Spend.keyHashLength size] at hi
    exact frame.byte (separate (by decide) (by decide) (by decide)) hi
  intro i hi
  exact frame.byte (separate (by decide) (by decide) (by decide)) hi

/-- The helper's prologue preserves both inline inputs. -/
theorem NullFindObjects.measured (p : NullFindObjects hash last.mem)
    (h : FindMeasured 1 last first after) (size : hash.length = 20) :
    NullFindObjects hash after.mem :=
  p.afterFrame size fun a k gap => h.kept a k (gap.storeField 96 192 (by decide))

/-- The two local scratch areas used in the loop leave both inputs unchanged. -/
theorem NullFindObjects.afterReads (p : NullFindObjects hash m)
    (h : FindReads m heap) (size : hash.length = 20) : NullFindObjects hash heap :=
  p.afterFrame size fun a k gap =>
    h a k (gap.storeField 0 112 (by decide)) (gap.storeField 120 96 (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
