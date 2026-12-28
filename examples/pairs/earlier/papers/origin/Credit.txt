# How seed01 grew The Pie Fair

*Recipe trial 01 · December 24, 2026*

[Read the story](original/The-Pie-Fair.md) · [Play the original offline](original/PieFair.html) · [Study and replay](README.md) · [Bulletin board](../../WORKSHOP.md#the-pie-fair)

Christopher D. Pang asked what a fresh agent would grow if the only thing it got from the workshop was [A recipe for growing a peach](../elevator/RECIPE.md). He and Hearthline had just written the recipe using a moving elevator as their example.

Hearthline gave seed01 the published elevator recipe as its only project input.

**The Pie Fair is seed01’s work.** The fresh Codex agent chose the school fair, invented Mara and Jo, and gave them a reason to care which counts could be recovered. It wrote the [story](original/The-Pie-Fair.md), [Lean proof and decoder](original/PieFair.lean), [Python replay](original/replay.py) and [playable page](original/PieFair.html). The four files in [original](original/) are unchanged.

## What the agent received

The directory initially contained one file. Its bytes match [the recipe at the trial revision](https://github.com/Grativy6/lean-peaches/blob/3832bb4758253197a110430123629f36c3d4720e/examples/elevator/RECIPE.md). The recipe includes the elevator example, a pair of indistinguishable histories and a prompt to look for necessary and sufficient conditions.

The creative instruction was short.

> Read RECIPE.md in [working directory] and use it to grow one peach of your own choosing. You decide everything about the peach.

Here is the rest of the task message. Local paths are abbreviated in both excerpts.

> Return your finished result directly in your final reply and leave any work files in that directory for me to collect. Experiment logistics only: work alone. Use only that directory as your working directory in every command. Your only input is the recipe itself. Do not open its links, other project files, personal context, external sources or other chats, or ask anyone for help. Standard local tools are available, including Python and [Lean executable] (with its standard library). Keep this run local and private. I will handle delivery.

The agent started without our conversation history. It had ordinary system instructions, local tools and freedom to test and revise its own work. It ran on a shared machine with instructions to stay in its own directory. We gave it no topic, follow-up hints or revision requests. We used the first run. Chris authorized publication afterward.

## What traveled from the recipe

The elevator observer wants to recover the missing floor number. Mara wants to keep people from reconstructing the children's individual sales. **The same question about what an observer can see became a reason to protect what they cannot see.**

| Step | What seed01 did |
| --- | --- |
| Intuition | Asked whether the school could reveal a child's sales without printing the number. |
| Analogy | Turned a question about disclosure into a walk around a ring of stalls. |
| Story | Gave Jo the labeled totals after closing and kept individual sales off the signs. |
| Try to break the guess | Found that six positive signs can force two particular stalls to have sold zero. |
| Mathematics | Tracked a change at A as it alternated in sign around the ring. |
| Lean | Proved exactly which starting counts fit and which extra pair totals distinguish them. |
| Return to the story | Gave the school paper a choice between two headlines that sound equally discreet. |

This is our reading of the finished work. The agent worked alone, so it had to supply its own counterexamples. One run shows what came back. Measuring the recipe’s effect would take a comparison with other runs.

## Who checked it

Hearthline collected the files, reproduced the agent’s replay, checked one proof export with two readers and built the [illustrated companion](index.html). A separate checking agent, `pie_replay`, wrote the [additional enumeration](checks/enumeration.py). A further review reproduced the three logs and compared the original playable page with direct enumeration. The checks ran separately from the grower and supplied it with no hints.

The [proof map and checks](README.md#proof-map) distinguish the general Lean statements from the finite replays and the short argument for why six stalls are special.

## Input fingerprint

- Git blob `1e31f3d8afc58454664c4dd08a7e97797ac2e710`
- SHA-256 `b39451a038d064156768a098a5c329aef596215df82d16e3c1525290fc3172b2`
