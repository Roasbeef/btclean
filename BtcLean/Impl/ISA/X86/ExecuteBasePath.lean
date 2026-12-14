import BtcLean.Impl.ISA.X86.ExecuteBaseValues

/-!
  # The two linked x86-64 calls to signature parsing

  Checked claims:
  * Both real guard checks use the original goroutine stack bound.
  * All memory writes fit in the combined parser and constructor stack area.
  * No runtime or cryptographic response intervenes between these calls.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

variable {s t u : State}

/-- The first call writes below the 808-byte upper bound and
nothing below the parser link. -/
theorem BaseParserCall.frame (call : BaseParserCall p sp s t) :
    Framed s.mem t.mem sp 808 := by
  obtain ⟨_, _, _, _, _, heap, tmp, first, last, eq⟩ := call
  have saved : Framed s.mem (baseSaved s.mem sp s.regs) sp 808 := by
    iterate 3 apply Framed.write (by decide)
    exact fun _ _ _ => rfl
  intro a n gap
  rw [eq]
  exact ((gap.storeField 72 8 (by decide)).read_store _ _).trans
    ((last _ _ (gap.storeField 360 112 (by decide))).trans
      ((first _ _ (gap.storeField 488 288 (by decide))).trans (saved _ _ gap)))

/-- The second call writes only the link, saved BP, 112-byte record and
seven spills, all inside the same stack area. -/
theorem ValueParserCall.frame (call : ValueParserCall p sp s t) :
    Framed s.mem t.mem sp 808 := by
  obtain ⟨_, _, _, _, _, heap, area, eq⟩ := call
  have saved : Framed s.mem (parserSaved s.mem sp s.regs) sp 808 := by
    iterate 8 apply Framed.write (by decide)
    exact fun _ _ _ => rfl
  intro a n gap
  rw [eq]
  have link : DisjointRead sp 8 a n := by simpa using gap.storeField 0 8 (by decide)
  exact (link.read_store _ _).trans ((area _ _ (gap.storeField 80 112 (by decide))).trans
    (saved _ _ gap))

/-- The two linked methods reach parseBaseSigAndPubkey with the original
arguments and all other memory outside their stack area intact. -/
theorem enterValueParser
    (mapped : Mapped btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier s.mem)
    (ex : UserSpan p.executable btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier.size)
    (parser : Mapped btcdAMD64ParseBaseSigVerifierBase btcdAMD64ParseBaseSigVerifier s.mem)
    (run : UserSpan p.executable btcdAMD64ParseBaseSigVerifierBase
      btcdAMD64ParseBaseSigVerifier.size)
    (write : UserSpan p.writable sp 808)
    (guard : UserSpan p.readable (s.regs 14 + 16) 8)
    (away : DisjointRead sp 808 (s.regs 14 + 16) 8)
    (room : (readLE s.mem (s.regs 14 + 16) 8).toNat < (sp + 208).toNat)
    (more : (readLE s.mem (s.regs 14 + 16) 8).toNat < (sp + 72).toNat)
    (pc : s.pc = btcdAMD64NewBaseSigVerifierBase) (top : s.regs 4 = sp + 480)
    (lo : s.regs 46 = 0) (hi : s.regs 47 = 0) :
    ∃ t u, BaseParserCall p sp s t ∧ ValueParserCall p sp t u ∧
      ParserArgs s u ∧ Framed s.mem u.mem sp 808 := by
  obtain ⟨t, first⟩ := callBaseParser mapped ex write guard room pc top lo hi
  obtain ⟨_, entry, rsp, _, args, _⟩ := id first
  obtain ⟨u, last⟩ := callValueParser (Eval.preserve first.1 parser run) run write
    (by rw [args.1]; exact guard) (by rw [args.1, first.frame _ _ away]; exact more)
    entry rsp (args.2.2.1.trans lo) (args.2.2.2.1.trans hi)
  exact ⟨t, u, first, last, args.trans last.2.2.2.2.1,
    fun a n gap => (last.frame a n gap).trans (first.frame a n gap)⟩

end BtcLean.Impl.ISA.X86.Execute
