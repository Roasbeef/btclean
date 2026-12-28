import BtcLean.Impl.ISA.X86.HashBCode
import BtcLean.Impl.ISA.X86.HashBRuns
import BtcLean.Impl.ISA.X86.HashRoutine
import BtcLean.Impl.ISA.X86.LoopImageSteady

/-!
  # The linked HashB for its callers on x86-64

  HashB runs as machine code. Only the allocator and sha256.Sum256 belong to
  the library.

  Checked claims:
  * Every run returns the SHA-256 digest of the argument in a new array.
  * The linked code gives the facts that the option of the annex needs.
-/

namespace BtcLean.Impl.ISA.X86.HashB

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- What a run of HashB needs. Each library call may use `depth` bytes of stack. -/
structure Needs (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat)
    (I : Word → Prop) (start : Memory) : Prop where
  /-- Permitted addresses are canonical. -/
  user : Canonical p
  /-- The code is linked. -/
  code : ∀ t ∈ [(btcdAMD64HashBBase, btcdAMD64HashB), (btcdAMD64NewObjectBase, btcdAMD64NewObject),
    (btcdAMD64Sha256Base, btcdAMD64Sha256)], Linked p I start t
  /-- The library serves the calls of the SHA-256 package. -/
  sha : ShaCalls p lib H depth fee
  /-- The library serves the allocator. -/
  make : ArrayRoutine p lib H (btcdAMD64Bytes32TypeBase, btcdAMD64Bytes32Type) 32 depth
  /-- The descriptor of the array type. -/
  type : Constant p I start (btcdAMD64Bytes32TypeBase, btcdAMD64Bytes32Type)

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth e fee cost most : Nat}
  {I J : Word → Prop} {start m heap : Memory} {s : State} {input : List UInt8}

/-- The needs depend only on the inputs. -/
theorem Needs.steady (h : Needs p lib H e fee I m) (same : ∀ x, I x → J x ∧ heap x = m x) :
    Needs p lib H e fee J heap :=
  { h with
    code := fun t mem => (h.code t mem).steady same
    type := h.type.steady same }

/-- Every run of HashB from its entry returns the digest in a new array. -/
theorem hash_run (needs : Needs p lib H e fee I start)
    (enter : GoEnter p H depth 32 here btcdAMD64HashB I start s) (deep : 80 + e ≤ depth)
    (short : input.length < 2 ^ 61) (size : s.regs 3 = word input.length)
    (fits : input.length ≤ (s.regs 1).toNat ∧ (s.regs 1).toNat < 2 ^ 63)
    (source : Source p H ⟨s.regs 4, depth, 32⟩ s.mem (s.regs 0) input.length)
    (text : ShaReply.argument s.mem (s.regs 0) (s.regs 3) = input)
    (room : H.charge 32 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ New p H (t.regs 0) 32 s.mem t.mem ∧ t.regs 3 = 32 ∧
      t.regs 1 = 32 ∧ ShaReply.argument t.mem (t.regs 0) 32 = Sha256.sha256 input ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 24)] (H.charge 32) s.mem t.mem) s := by
  have user := needs.user
  have code := needs.code (btcdAMD64HashBBase, btcdAMD64HashB) (.head _)
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := layout) (d := depth - 72)
    (rs := []) enter (show 72 + (depth - 72) ≤ depth by omega) (by decide)
  have push : 8 ≤ depth - 72 := by omega
  have calls : 8 + e ≤ depth - 72 := by omega
  have source : Source p H ⟨sp, depth - 72, layout.top⟩ s.mem (s.regs 0) input.length := by
    subst down
    exact source.callee (k := 72) (d := depth - 72) enter.frame.held (by dsimp only; omega)
      (show 104 ≤ 72 + 32 by decide)
  refine .block (alloc b.kept code user push run rfl rfl rfl) fun u ⟨m1, k1, at_, u0⟩ => ?_
  refine k1.array needs.make at_ (needs.code _ (by simp)) calls (by decide) needs.type u0
    (by omega) (of_decide_eq_true rfl) (by decide) fun v run k2 own new => ?_
  refine .block (digest k2.rebase code user push run rfl) fun u ⟨m2, k3, at_, u0, u3, u1⟩ => ?_
  have own := own.after k3.effect.grown
  have k3 := k2.join k3
  have input' := k3.source source
  have same : ShaReply.argument u.mem (u.regs 0) (u.regs 3) = input := by
    rw [← text, u0, u3]
    unfold ShaReply.argument
    congr 1
    funext i
    refine congrArg UInt8.ofBitVec ((k3.entered at_ push).same source i.val ?_)
    exact i.isLt.trans_eq (by rw [size]; exact Nat.mod_eq_of_lt (by omega))
  refine (needs.sha.single I start input u
    (at_.enter k3.frame (needs.code _ (by simp)) calls (by decide) (by decide)) short
    (u3.trans size) (by rw [u1]; exact fits)
    (by rw [u0]; exact k3.passes at_ calls (by decide) input') same).run
    fun t ⟨back, out, effect⟩ => ?_
  have k4 := k3.called at_ push effect (of_decide_eq_true rfl) (by decide)
  rw [at_.up] at out
  have own := (own.after (at_.hidden k3.frame push).grown).after effect.grown
  have b4 : Handles p H layout [(v.regs 0, 32)] sp (s.regs 14) (depth - 72) I start t.mem
      [(56, 8, v.regs 0), (72, 8, readLE s.mem (s.regs 4) 8)] 0 (v.regs 0) 32 [] t.mem :=
    ⟨⟨k4.rebase, .refl⟩, own, .head _, nofun, nofun⟩
  refine Served.block (leave b4 code user enter.canonical (at_.back back))
    fun w ⟨run, b5, w0, w3, w1⟩ => .done ?_
  have last : Stage p H layout [] sp (s.regs 14) (depth - 72) I start s.mem _ _ w.mem :=
    ⟨b5.stage.kept, k4.effect.absorb new.free b5.stage.effect⟩
  have ⟨back, effect⟩ := close last run
  refine ⟨back, by rw [w0]; exact .of_owned b5.own new.free, w3, w1, ?_,
    effect.weaken (by omega)⟩
  rw [w0, ← out]
  unfold ShaReply.argument
  congr 1
  funext i
  refine congrArg UInt8.ofBitVec (words_copied (n := 4) (fun j lt => ?_) i.val i.isLt)
  interval_cases j
  · exact (b5.holds (0, 8, _) (by field_mem)).trans (by simp [word])
  · exact b5.holds (8, 8, _) (by field_mem)
  · exact b5.holds (16, 8, _) (by field_mem)
  exact b5.holds (24, 8, _) (by field_mem)

/-- The linked code gives the facts that its callers need. -/
theorem Needs.runs (h : Needs p lib H e fee I m) (deep : 80 + e ≤ depth)
    (price : H.charge 32 ≤ cost) (few : most < 2 ^ 61) :
    HashBRuns p lib H depth most cost I m :=
  fun _ _ _ _ sub same enter short size fits source text room =>
    (hash_run (h.steady fun x mem => ⟨sub x mem, same x mem⟩) enter deep (by omega) size fits
      source text (price.trans room)).mono fun _ ⟨back, new, len, cap, out, effect⟩ =>
        ⟨back, new, len, cap, out, effect.weaken price⟩

end BtcLean.Impl.ISA.X86.HashB
