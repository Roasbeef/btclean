import BtcLean.Impl.ISA.RV64.EngineWitnessHashResult
import BtcLean.Impl.ISA.RV64.ExecuteHashObject
import BtcLean.Impl.ISA.RV64.ExecuteHashStore

/-!
  # Place the computed digest on the RV64 btcd stack

  Checked claims:
  * The handler fills the allocated object from the Hash160 return area.
  * The capacity and write barrier branches reach the four stores with
    the actual engine pointer, prior depth and allocation address.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {base : Word} {n : Nat}

open BtcLean.Impl.ISA.Core.Copy (Prefix)

variable {a b c : State}


/-- The twenty bytes at the handler's SP +8 go to the allocated
object before the four stores publish the third slot. -/
def HashUpdate (m heap : Memory) : Prop :=
  ∃ mid, Prefix m mid (hashBase old + 136 + 8) (window 4) 20 20 ∧
    heap = StackPush.write mid (window 0) (window 2) 2 (window 4) 20 20

private theorem writableHeap (lo : 0x4000000 ≤ base.toNat)
    (hi : base.toNat + n ≤ 0x4070000) : Span permissions.writable base n :=
  interval (hi.trans (by decide)) fun _ a b => .inr ⟨lo.trans a, b.trans_le hi⟩

/-- The object copy leaves the main stack header intact. -/
theorem AfterHash.head (before : AfterHash m sig signature key a b)
    (frame : Framed b.mem heap (window 4) 20) :
    SliceAt heap (window 0 + 288) (window 2) 2 1003 := by
  have miss : DisjointRead (window 4) 20 (window 0) 440 :=
    separate (by decide) (by decide) (by decide)
  have engine (off : Nat) (fit : off + 8 ≤ 440) := frame _ _ (miss.field off 8 fit)
  exact ⟨(engine 288 (by decide)).trans before.data.head.1,
    (engine 296 (by decide)).trans before.data.head.2.1,
    (engine 304 (by decide)).trans before.data.head.2.2⟩

/-- After the checked Hash160 return the handler takes the in-place
branch and writes the slice of the newly filled object. -/
theorem AfterHash.place (before : AfterHash m sig signature key a b)
    (setup : Setup permissions live old m) :
    CheckedArrives permissions b (fun c => c.pc = btcdRV64OpcodeHash160Base + 394 ∧
      c.regs 2 = hashBase old + 136 ∧ c.regs 27 = 0x6000 ∧ HashUpdate b.mem c.mem) := by
  have image := before.image
  obtain ⟨x, first, pc, stack, g, buf, _, copy⟩ :=
    fillHashObject image.1 image.2.1 (separate (by decide) (by decide +kernel) (by decide))
      (readable (by decide)) (writableHeap (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) before.top
      ⟨by decide, readable (by decide)⟩ before.result
  rw [← before.pc] at first
  have code := first.mapped image.1 image.2.1.2
  have receiver := (copy.1 _ _ (separate (by decide) (by decide) (by decide))).trans
    before.links.2.2
  obtain ⟨y, second, ready, top, gg, engine, ptr, main, len, same⟩ :=
    hashRoom (slots := 1003) (d := 2) code image.2.1 (stack.trans before.top)
      ⟨by decide, readable (by decide)⟩ receiver (readable (by decide)) (by decide)
      (before.head copy.1) (by decide) (by decide)
  rw [← pc] at second
  have env := setup.after before.data.kept
  have flag := (copy.1 _ _ (separate (by decide) (by decide) (by decide))).trans env.disabled
  obtain ⟨c, last, endAt, sp, thread, effect⟩ :=
    storeHash (second.mapped code image.2.1.2) image.2.1
      (separate (by decide) (by decide +kernel) (by decide))
      (separate (by decide) (by decide +kernel) (by decide))
      (writableHeap (by decide) (by decide)) (by decide)
      (writableHeap (by decide) (by decide)) (by decide)
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) env.flag (same.symm ▸ flag)
      engine main len
  rw [← ready] at last
  rw [same, ptr, buf] at effect
  exact ⟨c, first.trans (second.trans last), endAt, sp.trans top,
    thread.trans (gg.trans (g.trans before.thread)), x.mem, copy, effect⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
