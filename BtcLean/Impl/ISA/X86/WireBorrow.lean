import BtcLean.Impl.ISA.X86.WireEncodeBlocks
import BtcLean.Impl.ISA.X86.WireLend
import BtcLean.Impl.ISA.X86.WireLends

/-!
  # How btcd's x86-64 serializer gets its buffer

  BtcEncode saves its arguments and tries to receive a buffer from the pool.
  If the pool is empty, it allocates eight bytes.

  Checked claims:
  * Every run from the entry reaches the start of the serialization with a
    buffer that was not in use at the entry.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {tab digest sp g tx link : Word}
  {depth d fee : Nat} {I : Word → Prop} {start first : Memory} {msg : List UInt8} {s : State}

/-- The state in which the wrapper has the buffer `b`. -/
def Lent (p : Permissions) (H : GoHeap) (tab digest sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (tx link : Word) (msg : List UInt8) (b : Word) (u : State) : Prop :=
  Runs (Encode.here + 168) sp g u ∧ u.regs 2 = b ∧ u.regs 11 = 8 ∧ New p H b 8 first u.mem ∧
    Bench p H Encode.layout (.bare tab digest) sp g depth I start first
      (Encode.saved tx tab digest link) (H.charge 8) msg u.mem

/-- Every run from the entry gets a buffer. -/
theorem borrow_run
    (bench : Bench p H Encode.layout (.bare tab digest) sp g depth I start s.mem [(160, 8, link)]
      0 msg s.mem)
    (run : Runs Encode.here (sp + word 160) g s) (needs : Lends p lib H d fee I start)
    (deep : 8 + d ≤ depth) (args : Encode.Args tx tab digest s)
    (room : H.charge 8 ≤ H.room s.mem) :
    Served p lib (fun u => ∃ b, Lent p H tab digest sp g depth I start s.mem tx link msg b u)
      s := by
  have user := needs.user
  have code := needs.outer (btcdAMD64TxEncodeBase, btcdAMD64TxEncode) (by simp [lendTexts])
  have recv := needs.outer (btcdAMD64SelectRecvBase, btcdAMD64SelectRecv) (by simp [lendTexts])
  have make := needs.outer (btcdAMD64MakeSliceBase, btcdAMD64MakeSlice) (by simp [lendTexts])
  have some' : 8 ≤ depth := by omega
  refine Served.block (Encode.enter bench.kept code user run args) fun t ⟨run, k⟩ => ?_
  have bench := bench.turn k
  refine Served.block (Encode.ask bench.kept code user some' run needs.cell)
    fun u ⟨m, k, at_, u0, u3⟩ => ?_
  have bench := bench.turn k
  have even : sp.toNat % 8 = 0 := bench.kept.frame.aligned
  refine (needs.pool.recv I start u (at_.enter bench.kept.frame recv deep (by decide) (by decide))
    (u3.trans ((at_.frame bench.kept.frame some').read
      (needs.cell.mono fun _ h => h.2)).symm) ?_
    (by rw [u0]; exact bench.kept.part at_ deep (by decide) (by decide))).run
    fun v ⟨back, result, effect⟩ => ?_
  · rw [u0, BitVec.toNat_add]
    change (sp.toNat + 120) % 2 ^ 64 % 8 = 0
    omega
  rw [u0] at result effect
  have grown := (at_.hidden bench.kept.frame some').grown
  have k := bench.kept.visited at_ some' effect (rs := [(120, 24), (0, 16)]) (fun w mem => by
    rw [at_.up] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨_, .head _, rfl⟩
    exact ⟨_, .tail _ (.head _), congrArg (·, 16) (BitVec.add_zero sp).symm⟩)
    (of_decide_eq_true rfl) (by decide)
  have before := bench.effect.grown.trans grown
  have bench := bench.turn k
  have run := at_.back back
  rcases result with none | ⟨some, new, cap⟩
  · refine Served.block (Encode.miss bench.kept code user some' run none)
      fun w ⟨at_, w0, w3, w1⟩ => ?_
    have room : 0 + H.charge (GoElement.byte.width * 8) ≤ H.room v.mem := by
      have := bench.effect.grown.room
      change 0 + H.charge 8 ≤ _
      omega
    refine bench.kept.slice needs.slices at_ make deep (by decide) needs.byte w0 w3 w1 le_rfl
      (by decide) room (of_decide_eq_true rfl) (by decide) fun x run k _ fresh => ?_
    have old := bench.effect.grown
    have bench := bench.turn k
    refine Served.block (Encode.made bench.kept code run) fun y ⟨run, y2, y11, ym⟩ =>
      .done ⟨_, run, y2, y11, ?_, ?_⟩
    · rw [ym]
      exact fresh.toNew.before old
    rw [ym]
    exact bench.weaken (by change _ + (0 + H.charge 8) ≤ _; omega)
  refine Served.block (Encode.hit bench.kept code user run some (by
    rw [BitVec.add_assoc] at cap
    exact cap)) fun y ⟨run, y2, y11, ym⟩ => .done ⟨_, run, y2, y11, ?_, ?_⟩
  · rw [ym]
    exact new.before before
  rw [ym]
  exact bench.weaken (by omega)

end BtcLean.Impl.ISA.X86.Wire
