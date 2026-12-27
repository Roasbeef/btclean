import BtcLean.Impl.ISA.RV64.HashBCode
import BtcLean.Impl.ISA.RV64.HashBRuns
import BtcLean.Impl.ISA.RV64.LinkedMore
import BtcLean.Impl.ISA.RV64.ShaCalls
import BtcLean.Impl.ISA.SteadyInputs

/-!
  # The linked HashB for its callers on RV64

  HashB runs as machine code. Only the allocator and sha256.Sum256 belong to
  the library.

  Checked claims:
  * Every run returns the SHA-256 digest of the argument in a new array.
  * The linked code gives the facts that the option of the annex needs.
-/

namespace BtcLean.Impl.ISA.RV64.HashB

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.Stub (newJump singleJump)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86 (New)

/-- What a run of HashB needs. Each library call may use `depth` bytes of stack. -/
structure Needs (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat)
    (I : Word → Prop) (start : Memory) : Prop where
  /-- The code is linked. -/
  code : ∀ t ∈ [(btcdRV64HashBBase, btcdRV64HashB), newJump, singleJump,
    (btcdRV64NewObjectBase, btcdRV64NewObject), (btcdRV64Sha256Base, btcdRV64Sha256)],
    Linked p I start t
  /-- The library serves the calls of the SHA-256 package. -/
  sha : ShaCalls p lib H depth fee
  /-- The library serves the allocator. -/
  make : ArrayMakes p lib H (btcdRV64Bytes32TypeBase, btcdRV64Bytes32Type) 32 depth
  /-- The descriptor of the array type. -/
  type : Constant p I start (btcdRV64Bytes32TypeBase, btcdRV64Bytes32Type)

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth e fee cost most : Nat}
  {I J : Word → Prop} {start m heap : Memory} {s : State} {input : List UInt8}

/-- The needs depend only on the inputs. -/
theorem Needs.steady (h : Needs p lib H e fee I m) (same : ∀ x, I x → J x ∧ heap x = m x) :
    Needs p lib H e fee J heap :=
  { h with
    code := fun t mem => (h.code t mem).more (fun x one => (same x one).1)
      fun x one => (same x one).2
    type := h.type.steady same }

/-- Every run of HashB from its entry returns the digest in a new array. -/
theorem hash_run (needs : Needs p lib H e fee I start)
    (enter : GoEnter p H depth 32 here btcdRV64HashB I start s) (deep : 72 + e ≤ depth)
    (short : input.length < 2 ^ 61) (size : s.regs 11 = word input.length)
    (fits : input.length ≤ (s.regs 12).toNat) (legal : (s.regs 12).toNat < 2 ^ 63)
    (source : Source p H ⟨s.regs 2, depth, 32⟩ s.mem (s.regs 10) input.length)
    (text : ShaReply.argument s.mem (s.regs 10) (s.regs 11) = input)
    (room : H.charge 32 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ New p H (t.regs 10) 32 s.mem t.mem ∧ t.regs 11 = 32 ∧
      t.regs 12 = 32 ∧ ShaReply.argument t.mem (t.regs 10) 32 = Sha256.sha256 input ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 24)] (H.charge 32) s.mem t.mem) s := by
  have code := needs.code (btcdRV64HashBBase, btcdRV64HashB) (.head _)
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := layout) (d := depth - 72)
    (rs := []) enter (show 72 + (depth - 72) ≤ depth by omega) (by decide)
  have calls : e ≤ depth - 72 := by omega
  have source : Source p H ⟨sp, depth - 72, layout.top⟩ s.mem (s.regs 10) input.length := by
    subst down
    exact source.callee (k := 72) (d := depth - 72) enter.frame.held (by dsimp only; omega)
      (show 104 ≤ 72 + 32 by decide)
  refine .block (alloc b code (needs.code _ (by simp)) run rfl rfl rfl rfl)
    fun u ⟨b1, at_, u10⟩ => ?_
  have paid := b1.effect.grown.room
  refine b1.make needs.make at_ (needs.code _ (by simp)) calls (by decide) needs.type u10
    (by omega) (of_decide_eq_true rfl) (by decide) fun v run b2 new => ?_
  have own := new.owned b1.kept.frame
  have new := new.before b1.effect.grown
  refine .block (digest b2.rebase code (needs.code _ (by simp)) run rfl)
    fun u ⟨b3, at_, u10, u11, u12⟩ => ?_
  have own := own.after b3.effect.grown
  have new := new.after b3.effect.grown
  have b3 := b2.join b3
  have f := b3.kept.frame
  have same : ShaReply.argument u.mem (u.regs 10) (u.regs 11) = input := by
    rw [← text, u10, u11]
    unfold ShaReply.argument
    congr 1
    funext i
    refine congrArg UInt8.ofBitVec (b3.same source nofun i.val ?_)
    exact i.isLt.trans_eq (by rw [size]; exact Nat.mod_eq_of_lt (by omega))
  have low : 64 ≤ layout.top := by decide
  refine (needs.sha.single I start input u
    (at_.enter f (needs.code _ (by simp)) calls low (by decide)) short
    (u11.trans size) (by rw [u12]; exact fits) (by rw [u12]; exact legal)
    (by rw [u10, at_.run.stack]; exact (b3.source source).enter f calls low) same).run
    fun t ⟨back, out, effect⟩ => ?_
  have b4 := b3.called at_ effect (of_decide_eq_true rfl) (by decide)
  rw [at_.run.stack] at out
  refine Served.block (leave b4 code enter.even (at_.back back) (own.after effect.grown) new.free)
    fun w ⟨run, b5, grown, copied, w10, w11, w12⟩ => .done ?_
  have ⟨back, effect'⟩ := close b5 run
  refine ⟨back, ?_, w11, w12, by rw [w10, copied]; exact out, effect'.weaken (by omega)⟩
  rw [w10]
  exact (new.after effect.grown).after grown

/-- The linked code gives the facts that its callers need. -/
theorem Needs.runs (h : Needs p lib H e fee I m) (deep : 72 + e ≤ depth)
    (price : H.charge 32 ≤ cost) (few : most < 2 ^ 61) :
    HashBRuns p lib H depth most cost I m :=
  fun _ _ _ _ sub same enter short size fits legal source text room =>
    (hash_run (h.steady fun x mem => ⟨sub x mem, same x mem⟩) enter deep (by omega) size fits
      legal source text (price.trans room)).mono fun _ ⟨back, new, len, cap, out, effect⟩ =>
        ⟨back, new, len, cap, out, effect.weaken price⟩

end BtcLean.Impl.ISA.RV64.HashB
