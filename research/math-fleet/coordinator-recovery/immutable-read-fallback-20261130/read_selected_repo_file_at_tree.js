
async function readSelectedRepoFileAtTree(rootTree,path){
 const repository="tharunekam/open-math-agents";
 if(!/^[0-9a-f]{40}$/.test(rootTree)||path.startsWith("/")||path.split("/").some(p=>p===".."||!p))throw new Error("invalid immutable path");
 const cache=load("selected_repo_tree_cache")||{};
 let tree=rootTree,entry;
 const parts=path.split("/");
 for(let i=0;i<parts.length;i++){
  let data=cache[tree];
  if(!data){
   const r=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repository+"/git/trees/"+tree});
   if(r.isError)throw new Error("Git tree read unavailable");
   data=r.structuredContent?.content?JSON.parse(r.structuredContent.content):r.structuredContent;
   if(data.truncated||!Array.isArray(data.tree))throw new Error("Incomplete immutable tree");
   cache[tree]=data;
  }
  entry=data.tree.find(e=>e.path===parts[i]);
  if(!entry)throw new Error("Missing path: "+path);
  if(i<parts.length-1){if(entry.type!=="tree")throw new Error("Expected directory");tree=entry.sha;}
 }
 store("selected_repo_tree_cache",cache);
 if(entry.type!=="blob"||entry.mode!=="100644")throw new Error("Expected regular source blob");
 const r=await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:repository,blob_sha:entry.sha});
 if(r.isError)throw new Error("Immutable blob read unavailable");
 const content=r.structuredContent?.content;
 if(typeof content!=="string")throw new Error("Missing decoded blob text");
 return {sha:entry.sha,size:entry.size,content,root_tree:rootTree,path};
}
