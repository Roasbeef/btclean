import BtcLean.Impl.ISA.X86.WireLend
import BtcLean.Impl.ISA.X86.WireLends
import BtcLean.Impl.ISA.X86.WireTagBlocks

/-!
  # binary.Write of an integer on x86-64

  The callback of calcSignatureHash uses binary.Write for the hash type, and the
  BIP341 signature hash also for the version of the transaction. The hash of the
  input amounts uses it for each amount.

  Checked claims:
  * Every run with one of these integers appends its bytes to the writer and
    returns a nil error. The slice for the bytes comes from the allocator and
    the caller sees no trace of it.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open BtcLean.Impl.ISA.Wire (Integer Port Sink)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {n : Integer} {tab sink ptr : Word}
  {kind : Sink} {depth d : Nat} {I : Word → Prop} {start : Memory} {msg : List UInt8} {s : State}

/-- Every run of binary.Write with one of the integers appends its bytes to the
writer and returns nil. -/
theorem tag_run {v : Word} (enter : GoEnter p H depth 56 Tag.here btcdAMD64BinaryWrite I start s)
    (loans : Loans p lib H d I start) (tags : Tags p I start)
    (tables : Integer.Loaded n p I start)
    (serves : (Port.bare tab sink kind).Serves p lib H d I start)
    (deep : 432 ≤ depth ∧ 216 + d ≤ depth)
    (desk : Desk p H ⟨s.regs 4, depth, 56⟩ I (.bare tab sink kind) msg s.mem)
    (args : Tag.Args (Integer.type n).1 tab sink ptr s)
    (source : Source p H ⟨s.regs 4, depth, 56⟩ s.mem ptr n.width)
    (value : readLE s.mem ptr n.width = v) (short : kind.Fits (msg.length + n.width))
    (room : H.charge n.width + kind.fee ≤ H.room s.mem) :
    Served p lib (Wrote p H (.bare tab sink kind) 48 (H.charge n.width + kind.fee)
      (msg ++ n.encode v) s) s := by
  have wide : n.width = 4 ∨ n.width = 8 := by cases n <;> decide
  have one : GoElement.byte.width * n.width = n.width := Nat.one_mul _
  have user := loans.codes.1
  have code := tags.code (btcdAMD64BinaryWriteBase, btcdAMD64BinaryWrite) (by simp [tagTexts])
  have size := tags.code (btcdAMD64BinaryDataSizeBase, btcdAMD64BinaryDataSize)
    (by simp [tagTexts])
  have fast := tags.code (btcdAMD64BinaryFastBase, btcdAMD64BinaryFast) (by simp [tagTexts])
  have make := loans.outer (btcdAMD64MakeSliceBase, btcdAMD64MakeSlice) (by simp [lendTexts])
  obtain ⟨D, rfl⟩ : ∃ D, depth = 208 + D := ⟨depth - 208, by omega⟩
  have some' : 8 ≤ D := by omega
  have calls : 8 + d ≤ D := by omega
  have inner : 8 + 216 ≤ D := by omega
  obtain ⟨sp, down, run, bench, close⟩ := Bench.place (L := Tag.layout) (d := D) enter desk
    le_rfl (by decide)
  have base := bench.kept.frame
  have place := bench.desk.sink
  have source : Source p H ⟨sp, D, Tag.layout.top⟩ s.mem ptr n.width := down ▸ source.callee
    (k := 208) (d := D) (top := Tag.layout.top) enter.frame.held le_rfl
    (show 264 ≤ 208 + 56 by decide)
  have same {m heap : Memory} {l : Segwit.Fields} {cost : Nat}
      (k : Kept p H Tag.layout sp (s.regs 14) D I start m l cost heap)
      (source : Source p H ⟨sp, D, Tag.layout.top⟩ m ptr n.width) :
      readLE heap ptr n.width = readLE m ptr n.width := by
    simpa using k.load source 0 n.width (Nat.zero_add _).le
  refine Served.block (Tag.measure bench.kept code user some' run args) fun t ⟨m, k, at_, t0⟩ => ?_
  have value := (same k source).trans value
  have source := k.source source
  have still := bench.steady k
  have bench := bench.turn k
  refine (size_run (at_.enter bench.kept.frame size (d := 0) (by omega) (by decide) (by decide))
    user size tables.2.1 tables.2.2.1 t0).bind fun u ⟨back, u0, u3, effect⟩ => ?_
  have k := bench.kept.called at_ some' effect (of_decide_eq_true rfl) (by decide)
  have value := (same k source).trans value
  have source := k.source source
  have still := (bench.steady k).trans still
  have bench := bench.turn k
  refine Served.block (Tag.alloc bench.kept code user some' (at_.back back) u0
    (wide.imp (congrArg word) (congrArg word)) u3)
    fun v' ⟨m, k, at_, v0, v3, v1⟩ => ?_
  have value := (same k source).trans value
  have source := k.source source
  have still := (bench.steady k).trans still
  have bench := bench.turn k
  have room : 0 + H.charge (GoElement.byte.width * n.width) ≤ H.room m := by
    have := bench.effect.grown.room
    rw [one]
    omega
  refine bench.kept.slice loans.slices at_ make calls (by decide) loans.byte v0 v3 v1 le_rfl
    (by omega) room (of_decide_eq_true rfl) (by decide) fun x run k _ fresh => ?_
  have value := (same k source).trans value
  have source := k.source source
  have new := one ▸ fresh.toNew.before bench.effect.grown
  have still := (bench.steady k).trans still
  have bench := (bench.turn k).weaken (more := H.charge n.width)
    (by rw [one]; omega)
  refine Served.block (Tag.fast bench.kept code user some' run rfl) fun y ⟨m, k, at_, args⟩ => ?_
  have value := (same k source).trans value
  have source := k.source source
  have new := new.after k.effect.grown
  have still := (bench.steady k).trans still
  have bench := bench.turn k
  have lent := bench.borrow new
    (fun r mem => (place.owned r (still ▸ mem)).miss new.free) base
  have own := lent.kept.entered at_ some'
  refine (fast_run (v := v) (at_.enter lent.kept.frame fast inner (by decide) (by decide)) tags
    tables le_rfl (lent.lend at_ inner (by decide)) (.head _) args
    (lent.kept.passes at_ inner (by decide) source)
    ((same own source).trans value)).bind
    fun z ⟨back, stored, wired⟩ => ?_
  have lent := lent.pass at_ some' wired (of_decide_eq_true rfl) (by decide)
  refine Served.block (Tag.send (w := .lent tab sink _ n.width kind) lent code user serves some'
    (at_.back back)) fun q ⟨at_, q0, q3, q1, q7⟩ => ?_
  have size : (n.encode v).length = n.width := n.encode_length v
  obtain ⟨part, apart⟩ := lent.source (.head _) (n := n.width) le_rfl
  have cash := bench.room (more := kind.fee) (by omega)
  refine lent.write (w := .lent tab sink _ n.width kind) (input := n.encode v) serves at_ calls
    (by decide) q0 q3
    (by rw [q1, size]) (by rw [q7, size, word, BitVec.toNat_ofNat]; omega)
    (by rw [size]; exact part) (by rw [size]; exact apart) (stored_argument stored (by omega))
    (by rw [size]; exact short) (by omega) (by dsimp only; omega) (of_decide_eq_true rfl)
    (by decide) fun r run r3 lent => ?_
  have bench := bench.abandon new lent
  refine Served.block (Tag.leave (bench.forget (l' := [(208, 8, _)])
    (List.forall_mem_cons.mpr ⟨by field_mem, List.forall_mem_nil _⟩)).kept code user
    enter.canonical run r3) fun e ⟨run, e0, em⟩ => .done ?_
  have ⟨back, wired⟩ := close (em ▸ bench.weaken (more := H.charge n.width + kind.fee)
    (by dsimp only; omega)) run
  exact ⟨back, e0, wired⟩

end BtcLean.Impl.ISA.X86.Wire
