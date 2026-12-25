import BtcLean.Impl.ISA.X86.ExecuteDupFinish
import BtcLean.Impl.ISA.X86.ExecuteSplitRun

/-!
  # Two linked Steps with a duplicated unlocking payload

  Checked claims:
  * The first Step preserves the inherited item across the switch.
  * The second Step charges OP_DUP and duplicates the original header.
  * The linked return conveys the truth of that same payload.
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

open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {old data g : Word} {slots size n : Nat} {live : Word → Prop} {heap : Memory}
    {s t : State} {pk : List UInt8}
variable {u w : State} {bytes sig rest : List UInt8} {pos start cap count : Nat}
  {bp ra pair alt script sigCap index ordinal : Word} {token : Script.Token}

open BtcLean.Impl.ISA.RV64.Execute (Plain)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

variable {respond : State → Option State} {limit : Word} {first : Script.Token}

/-- Starting with the actual unlocking push, Execute changes scripts,
duplicates the inherited item and tests the new top at the final return. -/
theorem FirstPush.executeDup
    (req : FirstPush p live m old fs vm main (r 5) ra (r 14) script sig sigCap.toNat
      first [] s u)
    (h : Success p live old fs vm pair m r script (word sig.length) sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (src : ParseInput p live m old (r 14) script sigCap sig)
    (ctx : ParseInput p live m old (r 14) (r 0) (r 1) [118])
    (code : DispatchImages p live old m)
    (helper : Loaded live old m btcdAMD64DupNBase btcdAMD64DupN
      (UserSpan p.executable btcdAMD64DupNBase btcdAMD64DupN.size))
    (deep : DupFrame p live old vm main 1003)
    (room : (readLE m (r 14 + 16) 8).toNat < (dupBase (child old) + 128).toNat)
    (clear : Clear old vm 440) (free : StackClear live old) (headers : Clear old pair 48)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (link : ra.toNat < 2 ^ 47) (length : r 3 = 1)
    (nonempty : 0 < sig.length) (pos : 0 < first.data.length)
    (sigSmall : sig.length ≤ 10000) (size : first.data.length ≤ 520)
    (calls : SplitPushCalls p live respond m old fs vm pair main (r 5) ra (r 14) (invoke s ra)) :
    SplitPushReturn p live respond m old fs vm (r 5) ra (r 14) (invoke s ra)
      (Script.castToBool first.data) := by
  obtain ⟨during, regions, runtime, later⟩ := calls
  have nz : r 3 ≠ 0 := by rw [length]; decide
  obtain ⟨t, via, ready, plain, policy, _, item⟩ :=
    req.switch h env images image src ctx code clear free headers outside drop regions runtime clean
      nonempty sigSmall length nz (by decide) ctx.valid
  have depth : readLE t.mem (vm + 296) 8 = 1 := by
    simpa [BitVec.add_assoc, word] using ready.header.2.1
  have pc := ready.entry.1
  have idx := ready.context.1
  have response := later t via pc idx depth
  obtain ⟨_, v, path, _, w, run, _, last, post, _, duplicate⟩ :=
    ready.dup (d := 0) (count := 0) item src (.of h) env images image ctx code helper deep room
      free clear outside (by decide) (by decide) (by decide) rfl
  exact ⟨during, t, via, pc, idx, depth,
    post.finish (path.trace.trans (run.tail last)) duplicate plain policy src h env images
      image ctx clear free outside drop checks pos size link response⟩

end BtcLean.Impl.ISA.X86.Execute
